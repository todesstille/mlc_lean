module

public import LeanLibrary.ComplexDynamics.SourceMotion.Result

/-! A moving seed from the interior of the marked half-strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StripSeed

open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- Only the open part of the strip needs a convergence hypothesis. -/
structure Incoming (f : ℂ → ℂ) (S : Set ℂ) (Z : ℂ → ℂ)
    (G U : ℕ → ℂ → ℂ) (B : ℕ → ℝ) : Prop where
  based : Based f S
  model : Reference f Z
  grows : Tendsto B atTop atTop
  changes : ∀ w : ℂ, 1 < w.re → Moves U Z w
  analytic : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (U n) (band (B n))
  mark : ∀ᶠ n in atTop, U n 1 = criticalValue
  abel : ∀ᶠ n in atTop, ∀ w ∈ band (B n), w+1 ∈ band (B n) → G n (U n w) = U n (w+1)

def clock (Z : ℂ → ℂ) := invFunOn Z target

def shifted (Z : ℂ → ℂ) (U : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := U n (clock Z z)

def seed (f Z : ℂ → ℂ) (M U : ℕ → ℂ → ℂ) := pull f M (shifted Z U)

variable (d : Incoming f S Z G U B) (b : Family f S criticalValue G M T)

include d in
theorem in_source (hx : x ∈ target) : Z x ∈ S :=
  d.based.contains (mem_ball_zero_iff.mpr (by linarith [(d.model.small _ hx).2]))

include d in
theorem regular_on (hx : x ∈ target) : deriv f (Z x) ≠ 0 :=
  norm_pos_iff.mp (by linarith [(d.model.safe _ hx).regular])

include d in
theorem read (hx : x ∈ target) : clock Z (Z x) = x :=
  d.model.injective.leftInvOn_invFunOn hx

include d in
theorem clock_moves (hx : 1 < x.re) : Moves (shifted Z U) id (Z x) := by
  have ht : target ∈ 𝓝 x := continuous_re.continuousAt.eventually (le_mem_nhds hx)
  have ha := d.model.analytic x (mem_of_mem_nhds ht)
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨_,ht,d.model.injective⟩
  have hl : clock Z ∘ Z =ᶠ[𝓝 x] id :=
    (show ∀ᶠ z in 𝓝 x, z ∈ target from ht).mono (fun _ hz => read d hz)
  have hh : AnalyticAt ℂ (clock Z) (Z x) :=
    (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr hl.symm)
  have he : Z ∘ clock Z =ᶠ[𝓝 (Z x)] id := by
    obtain ⟨g,hg₀,hl',hr,_⟩ := first_near ha hd
    have hg : ContinuousAt g (Z x) := hg₀.continuousAt
    have hv : ∀ᶠ y in 𝓝 (Z x), g y ∈ target :=
      hg.tendsto.eventually (by rw [show g (Z x) = x from hl'.self_of_nhds];exact ht)
    filter_upwards [hr,hv] with y hy hm
    change Z (clock Z y) = y
    rw [← hy, read d hm]
  have hu := d.changes x hx
  have hu' : Moves U Z (clock Z (Z x)) := by rwa [read d (mem_of_mem_nhds ht)]
  exact (hu'.comp (stationary hh)).source he.symm

include d b in
theorem seed_lift (hx : x ∈ target) :
    Moves (seed f Z M U) id (Z x) ∧
    ∀ᶠ p in along (Z x), G p.1 (seed f Z M U p.1 p.2) = shifted Z U p.1 (f p.2) := by
  have ht : Moves (shifted Z U) id (f (Z x)) := by
    rw [d.model.add _ hx]
    apply clock_moves d
    rw [add_re,one_re]; change 1 ≤ x.re at hx;linarith
  obtain ⟨hm,he⟩ := regular_move (b.analytic _ (in_source (Z := Z) d hx)) (regular_on d hx) ht
  refine ⟨(b.changes _ (in_source (Z := Z) d hx)).comp (f := id) hm,?_⟩
  filter_upwards [hm.maps (show S ∈ 𝓝 (id (Z x)) from b.domain.mem_nhds (in_source (Z := Z) d hx)),he] with p hz hp
  exact ((b.conjugate _ _ hz).2.trans hp)

include d b in
theorem translated (hx : x ∈ target) :
    ∀ᶠ q in along x, q.2 ∈ target →
      G q.1 (seed f Z M U q.1 (Z q.2)) = U q.1 (q.2+1) := by
  have ht := (stationary (d.model.analytic _ hx)).limit.pair
  filter_upwards [ht.eventually (seed_lift d b hx).2] with p hp hz
  change G p.1 (seed f Z M U p.1 (Z p.2)) = shifted Z U p.1 (f (Z p.2)) at hp
  rw [hp,shifted,d.model.add _ hz,read d (by simpa using nat_target hz 1)]

include d b in
theorem marked :
    ∀ᶠ n in atTop, seed f Z M U n criticalValue = criticalValue := by
  have hx := LeanLibrary.AttractingSector.one_mem
  have hk := (seed_lift d b hx).1.limit.eval tendsto_id tendsto_const_nhds
  rw [id_eq,d.model.marked] at hk
  have hh : criticalValue ∈ S := d.model.marked ▸ in_source d hx
  have hd : deriv f criticalValue ≠ 0 := d.model.marked ▸ regular_on d hx
  have ht : Tendsto (fun n : ℕ => (n,(1:ℂ))) atTop (along 1) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [same_regular b hh hd tendsto_id hk tendsto_const_nhds,
    ht.eventually (translated d b hx),d.mark,d.abel,d.grows.eventually (eventually_ge_atTop 2)]
    with n hi he hm ha hn
  apply hi
  have hl := he hx
  change G n (seed f Z M U n (Z 1)) = U n (1+1) at hl
  rw [d.model.marked] at hl
  have hr := ha 1 ⟨hx,by simpa using (show (1:ℝ) ≤ B n by linarith)⟩
    (by norm_num [band,target];exact hn)
  rw [hm] at hr
  exact hl.trans hr.symm

end LeanLibrary.StripSeed
