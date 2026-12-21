module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem joint_continuity (p : ℕ) :
    Continuous (fun w : ℂ × ℂ => (quadraticMap w.1)^[p] w.2) ∧ Continuous (value p) := by
  -- BEGIN PROOF
  let F (w : ℂ × ℂ) := (quadraticMap w.1)^[p] w.2
  have hFdef : uncurry (family 0 p) = F := by
    funext w
    change (quadraticMap (0 + w.1))^[p] w.2 = (quadraticMap w.1)^[p] w.2
    rw [zero_add]
  have hF (w : ℂ × ℂ) : AnalyticAt ℂ F w := hFdef ▸ analytic_family 0 p w
  refine ⟨continuous_iff_continuousAt.mpr (fun w => (hF w).continuousAt), ?_⟩
  have heq : value p = fun w => fderiv ℂ F w (0, 1) := by
    funext w
    exact ((hF w).differentiableAt.hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).continuous.comp
    (continuous_iff_continuousAt.mpr fun w => (hF w).fderiv.continuousAt)
  -- END PROOF

end LeanLibrary.HyperbolicComponents
