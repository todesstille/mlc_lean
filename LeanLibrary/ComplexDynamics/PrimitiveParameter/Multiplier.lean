module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem analytic_moving (c : ℂ) (p : ℕ) (w : ℂ × ℂ) :
    AnalyticAt ℂ (movingMultiplier c p) w := by
  -- BEGIN PROOF
  let F := uncurry (family c p)
  have hF (v : ℂ × ℂ) : AnalyticAt ℂ F v := analytic_family c p v
  have heq : movingMultiplier c p = (fun v => fderiv ℂ F v (0, 1)) := by
    funext v
    exact ((hF v).differentiableAt.hasFDerivAt.comp_hasDerivAt v.2
      ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2))).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hF w).fderiv
  -- END PROOF

end LeanLibrary.PrimitiveParameter
