module

public import LeanLibrary.ComplexDynamics.PlaneExtension.Change

/-! Realizing near-identity motions on bounded sets by global maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PlaneExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {L : ℝ≥0}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

theorem supported (hK : IsBounded K) (hk : (0:ℂ) ∈ K) (h₀ : f 0 = 0)
    (hf : LipschitzOnWith (1/4 : ℝ≥0) f K) :
    ∃ g, LipschitzWith (1/2 : ℝ≥0) g ∧ EqOn g f K ∧ ∀ᶠ z in cobounded ℂ, g z = 0 := by
  obtain ⟨r,hr⟩ := hK.subset_ball 0
  let S := (ball (0:ℂ) (2*r))ᶜ
  have far {x : ℂ} (hx : x ∈ S) : 2*r ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
  have near {x : ℂ} (hx : x ∈ K) : ‖x‖ < r := mem_ball_zero_iff.mp (hr hx)
  have hout {x : ℂ} (hx : x ∈ S) : x ∉ K := fun h =>
    (by linarith [near h,far hx,norm_nonneg x])
  have cross {x y : ℂ} (hx : x ∈ K) (hy : y ∈ S) :
      ‖K.indicator f x-K.indicator f y‖ ≤ ((1/4:ℝ≥0):ℝ)*‖x-y‖ := by
    have hh := hf.norm_sub_le hx hk
    rw [h₀,sub_zero,sub_zero] at hh
    rw [indicator_of_mem hx,indicator_of_notMem (hout hy),sub_zero,norm_sub_rev x y]
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le y x,near hx,far hy])
      (by positivity))
  have hl : LipschitzOnWith (1/4:ℝ≥0) (K.indicator f) (K ∪ S) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro x (hx|hx) y (hy|hy)
    · rw [indicator_of_mem hx,indicator_of_mem hy]
      exact hf.norm_sub_le hx hy
    · exact cross hx hy
    · rw [norm_sub_rev,norm_sub_rev x y];exact cross hy hx
    · rw [indicator_of_notMem (hout hx),indicator_of_notMem (hout hy),sub_zero,norm_zero]
      positivity
  obtain ⟨g,hg,he⟩ := extend_small hl
  refine ⟨g,hg,fun _ hz => (he (Or.inl hz)).trans (indicator_of_mem hz f),?_⟩
  have hs : S ∈ cobounded ℂ := isBounded_def.mp isBounded_ball
  filter_upwards [hs] with z hz
  exact (he (Or.inr hz)).trans (indicator_of_notMem (hout hz) f)

/-- A scaled difference bound on a possibly nonlinear parametrization.
No regularity of the set outside the parametrized part is needed. -/
theorem match_maps (hK : IsBounded (f '' K)) (hk : (0:ℂ) ∈ K)
    (hf : InjOn f K) (h₀ : f 0 = 0) (hg : g 0 = 0)
    (hh : ∀ x ∈ K, ∀ y ∈ K, ‖(g x-f x)-(g y-f y)‖ ≤ 1/4 * ‖f x-f y‖) :
    ∃ H, Ambient H ∧ ∀ z ∈ K, H (f z) = g z := by
  let d (w : ℂ) := g (invFunOn f K w) - w
  have he {z : ℂ} (hz : z ∈ K) : d (f z) = g z - f z := by
    unfold d;rw [hf.leftInvOn_invFunOn hz]
  have h₁ : d 0 = 0 := by simpa only [h₀,hg,sub_zero] using he hk
  have hl : LipschitzOnWith (1/4:ℝ≥0) d (f '' K) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he hx,he hy]
    simpa using hh _ hx _ hy
  obtain ⟨u,hu,hu',hv⟩ := supported hK ⟨0,hk,h₀⟩ h₁ hl
  obtain ⟨H,hH,hH'⟩ := change hu hv
  refine ⟨H,hH,fun z hz => ?_⟩
  rw [hH',hu' (mem_image_of_mem f hz),he hz,add_sub_cancel]

end LeanLibrary.PlaneExtension
