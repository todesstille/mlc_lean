module

public import LeanLibrary.ComplexDynamics.StripSeed.Interior

/-! Agreement up to the whole marked boundary by analytic continuation. -/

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
variable (d : Incoming f S Z G U B) (b : Family f S criticalValue G M T)

include d b in
theorem initial_germ : ∀ᶠ n in atTop, ∃ᶠ z in 𝓝[≠] (1:ℂ),
    seed f Z M U n (Z z) = U n z := by
  have hx := LeanLibrary.AttractingSector.one_mem
  obtain ⟨V,ho,hV,h⟩ := unpack (P := fun n x => x ∈ target →
    G n (seed f Z M U n (Z x)) = U n (x+1)) (translated d b hx)
  obtain ⟨r,hr,hi⟩ := (moving_map b (in_source d hx)).local_inj (regular_on d hx)
  rw [d.model.marked] at hi
  have ha := (seed_lift d b hx).1.regular
  have ht : Tendsto (fun n : ℕ => (n,Z 1)) atTop (along (Z 1)) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [h,hi,ht.eventually ha,marked d b,d.mark,d.analytic,d.abel,
    d.grows.eventually (eventually_ge_atTop 3)] with n he hn han hseed hm hu hb hB
  have hz : (1:ℂ) ∈ band (B n) := ⟨hx,by rw [one_re];linarith⟩
  have hs : ContinuousAt (seed f Z M U n ∘ Z) 1 :=
    (show AnalyticAt ℂ (seed f Z M U n) (Z 1) from han).continuousAt.comp
      (d.model.analytic _ hx).continuousAt
  have h₁ : ∀ᶠ z in 𝓝 (1:ℂ), seed f Z M U n (Z z) ∈ ball criticalValue r :=
    hs.preimage_mem_nhds (by rw [comp_apply,d.model.marked,hseed];exact ball_mem_nhds _ hr)
  have h₂ : ∀ᶠ z in 𝓝 (1:ℂ), U n z ∈ ball criticalValue r :=
    (hu _ hz).continuousAt.preimage_mem_nhds (by rw [hm];exact ball_mem_nhds _ hr)
  have h₃ : ∀ᶠ z in 𝓝 (1:ℂ), z.re < 2 := continuous_re.continuousAt.eventually
    (gt_mem_nhds (by norm_num : (1:ℂ).re < 2))
  refine ((NormalizedTransit.vertical hz).and_eventually (eventually_nhdsWithin_of_eventually_nhds
    ((ho.eventually_mem hV).and (h₁.and (h₂.and h₃))))).mono ?_
  rintro z ⟨hz',hv,hx',hy',hr'⟩
  apply hn hx' hy'
  rw [he z hv hz'.1,hb z hz']
  exact ⟨by simpa using nat_target hz'.1 1,by rw [add_re,one_re];linarith⟩

theorem closed_target : IsClosed target := isClosed_le continuous_const continuous_re

include d b in
theorem agrees (hk : IsCompact K) (hi : K ⊆ target) :
    ∀ᶠ n in atTop, ∀ z ∈ K, seed f Z M U n (Z z) = U n z := by
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  let V := target ∩ closedBall (0:ℂ) (max 1 r)
  have hc : IsCompact V := (isCompact_closedBall _ _).inter_left closed_target
  have hp : IsPreconnected V :=
    ((convex_halfSpace_re_ge 1).inter (convex_closedBall _ _)).isPreconnected
  have hx : (1:ℂ) ∈ V := ⟨LeanLibrary.AttractingSector.one_mem,
    by rw [mem_closedBall_zero_iff,norm_one];exact le_max_left _ _⟩
  have ha := compact (hc.image_of_continuousOn (d.model.analytic.continuousOn.mono
    (show V ⊆ target from inter_subset_left))) (P := fun n z => AnalyticAt ℂ (seed f Z M U n) z)
    (by rintro _ ⟨z,hz,rfl⟩;exact (seed_lift d b hz.1).1.regular)
  filter_upwards [initial_germ d b,ha,d.analytic,d.grows.eventually (eventually_ge_atTop (max 1 r))]
    with n he hn hu hB z hz
  have ha' : AnalyticOnNhd ℂ (U n) V := fun x hx => hu _
    ⟨hx.1,(Complex.re_le_norm _).trans ((mem_closedBall_zero_iff.mp hx.2).trans hB)⟩
  have hm : z ∈ V := ⟨hi hz,mem_closedBall_zero_iff.mpr ((hr z hz).trans (le_max_right _ _))⟩
  have hn' : AnalyticOnNhd ℂ (seed f Z M U n ∘ Z) V := fun x hx =>
    (hn _ (mem_image_of_mem Z hx)).comp (d.model.analytic _ hx.1)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hn' ha' hp hx he hm

end LeanLibrary.StripSeed
