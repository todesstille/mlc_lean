module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem jacobian_data (c w : ℂ) :
    HasFDerivAt (quadraticMap c) (jac w) w ∧
    |(jac w).det| = ‖2 * w‖^2 := by
  -- BEGIN PROOF
  refine ⟨(hasDerivAt_quadraticMap c w).hasFDerivAt.restrictScalars ℝ, ?_⟩
  simp [jac, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
