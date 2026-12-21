module

public import LeanLibrary.ComplexDynamics.EscapePaths.Outgoing

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

def passage (G : ℕ → ℂ × ℂ → ℂ) (a : ℂ) (n k : ℕ) (z : ℂ) :=
  moved G k n (tune a k z)

def rootEquation (G : ℕ → ℂ × ℂ → ℂ) (C : ℕ → J → ℂ → ℂ)
    (a : ℂ) (n k : ℕ) (t : J) (z : ℂ) :=
  passage G a n k z - adjusted C a n k t z

/-- The outgoing compact convergence from ordinary petal theory, in
the shifted time coordinate k-z. There is no prescribed inverse
parameter or parameter path in this input. -/
structure PassageLimit (a : ℂ) (U : ℂ → ℂ) (V : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) : Prop where
  op : IsOpen V
  hol : AnalyticOnNhd ℂ U V
  inj : InjOn U V
  analytic : ∀ K ⊆ V, IsCompact K → ∀ᶠ p : ℕ × ℕ in atTop,
    AnalyticOnNhd ℂ (passage G a p.1 p.2) K
  limit : ∀ K ⊆ V, IsCompact K →
    TendstoUniformlyOn (fun p : ℕ × ℕ => passage G a p.1 p.2) U atTop K

theorem PassageLimit.window (h : PassageLimit a U V G) (hb : Continuous b)
    (hm : ∀ t, b t ∈ V) (he : 0 < ε) :
    ∃ r δ, r < ε ∧ Window U V (range b) r δ := by
  refine windows h.op h.hol (isCompact_range hb) (range_subset_iff.mpr hm) ?_ he
  rintro _ ⟨t,rfl⟩
  exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.hol _ (hm t))).mp
    ⟨V,h.op.mem_nhds (hm t),h.inj⟩

theorem PassageLimit.solve (h : PassageLimit a U V G) (ho : Outgoing a U b C)
    (hw : Window U V (range b) r δ) :
    ∀ᶠ p : ℕ × ℕ in atTop,
      ∃ f, Route (rootEquation G C a p.1 p.2) b r f := by
  have hc := disks_compact ho.cont r
  have hv : disks b r ⊆ V := by
    intro z hz
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    exact hw.fits _ (mem_range_self t) ht
  have he : 0 < δ*r/8 := by have := hw.pos; have := hw.lower; positivity
  filter_upwards [h.analytic _ hv hc,Metric.tendstoUniformlyOn_iff.mp
    (h.limit _ hv hc) _ he,ho.adjust hc he] with p ha hl hh
  have hu (t : J) : closedBall (b t) (2*r) ⊆ disks b r :=
    fun z hz => mem_iUnion.mpr ⟨t,hz⟩
  have hz : tubePath b r ⊆ univ ×ˢ disks b r := fun z h =>
    ⟨mem_univ _,hu _ (closedBall_subset_closedBall (by linarith [hw.pos]) h)⟩
  refine route hw ho.cont (fun t => mem_range_self t)
    (fun t z h => (ha z (hu t h)).fun_sub (hh.1 t z (hu t h)))
    ((ha.continuousOn.comp continuousOn_snd (fun _ hx => (hz hx).2)).sub (hh.2.1.mono hz)) ?_
  intro t z ht
  let P := passage G a p.1 p.2
  let T := adjusted C a p.1 p.2 t
  have hl' : ‖P z - U z‖ < δ*r/8 := by
    rw [← dist_eq_norm,dist_comm]; exact hl _ (hu t ht)
  change ‖P z - T z - (U z - U (b t))‖ ≤ _
  rw [show P z - T z - (U z - U (b t)) = P z - U z - (T z - U (b t)) by abel]
  exact (norm_sub_le _ _).trans (by linarith [show ‖T z - U (b t)‖ ≤ δ*r/8 from hh.2.2 t _ (hu t ht)])

end LeanLibrary.EscapePaths
