module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem center_motion {c : ℂ} {p : ℕ} {x : ℂ → ℂ} {U : ℂ × ℂ → ℂ}
    (hp : 0 < p) (hx : Satellite.Parent (family c p) 0 x)
    (hu : AnalyticAt ℂ U (0,0)) (hn : U (0,0) ≠ 0)
    (hs : ∀ t z, family c p t z - family c p 0 z = t * U (t,z)) :
    deriv x 0 ≠ 0 := by
  -- BEGIN PROOF
  let F := family c p 0
  have hdF : Differentiable ℂ F := (differentiable_quadraticMap (c + 0)).iterate p
  have hF0 : deriv F 0 = 0 := by
    change deriv ((quadraticMap (c + 0))^[p]) 0 = 0
    rw [Dynamics.deriv_iterate_eq_prod (fun _ _ ↦
      (differentiable_quadraticMap (c + 0)).differentiableAt)]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hp) (by simp)
  have he : (fun t ↦ x t - F (x t)) =ᶠ[𝓝 0] fun t ↦ t * U (t, x t) := by
    filter_upwards [hx.fixed] with t ht
    simpa only [ht] using hs t (x t)
  have hF_at : HasDerivAt F 0 (x 0) := by
    rw [hx.value]
    exact (hdF 0).hasDerivAt.congr_deriv hF0
  have hdx := hx.analytic.differentiableAt.hasDerivAt
  have hleft : HasDerivAt (fun t ↦ x t - F (x t)) (deriv x 0) 0 := by
    simpa only [Function.comp_apply, zero_mul, sub_zero] using hdx.fun_sub (hF_at.comp 0 hdx)
  have hU : AnalyticAt ℂ (fun t ↦ U (t, x t)) 0 :=
    hu.comp_of_eq (analyticAt_id.prod hx.analytic) (by simp [hx.value])
  have hright : HasDerivAt (fun t ↦ t * U (t, x t)) (U (0, 0)) 0 := by
    simpa only [hx.value, one_mul, zero_mul, add_zero, zero_add] using
      (hasDerivAt_id' (0 : ℂ)).fun_mul hU.differentiableAt.hasDerivAt
  rwa [← hright.deriv, ← he.deriv_eq, hleft.deriv] at hn
  -- END PROOF

end LeanLibrary.PrimitiveParameter
