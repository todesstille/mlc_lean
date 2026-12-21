module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem square_normal_form {g : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ g a)
    (ho : analyticOrderAt g a = 2)
    (hr : ∀ H : ℂ → ℂ, AnalyticAt ℂ H a → H a ≠ 0 →
      ∃ s : ℂ → ℂ, AnalyticAt ℂ s a ∧ s a ≠ 0 ∧ ∀ᶠ l in 𝓝 a, s l ^ 2 = H l) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k a ∧ k a = 0 ∧ deriv k a ≠ 0 ∧
      ∀ᶠ l in 𝓝 a, g l = k l ^ 2 := by
  -- BEGIN PROOF
  obtain ⟨H, hH, hHne, hfact⟩ := (ha.analyticOrderAt_eq_natCast (n := 2)).mp ho
  obtain ⟨s, hs, hsne, hsquare⟩ := hr H hH hHne
  refine ⟨fun l => (l - a) * s l, (analyticAt_id.fun_sub analyticAt_const).fun_mul hs,
    by simp, ?_, ?_⟩
  · have hderiv : HasDerivAt (fun l => (l - a) * s l) (s a) a := by
      simpa using ((hasDerivAt_id' a).sub_const a).fun_mul hs.differentiableAt.hasDerivAt
    rw [hderiv.deriv]
    exact hsne
  · filter_upwards [hfact, hsquare] with l hgl hsl
    rw [mul_pow, hsl]
    simpa only [smul_eq_mul] using hgl
  -- END PROOF

end LeanLibrary.PrimitiveParameter
