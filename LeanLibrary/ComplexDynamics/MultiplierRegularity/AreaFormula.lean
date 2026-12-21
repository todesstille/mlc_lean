module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem area_formula {c : ℂ} {S A : Set ℂ} (H : ℂ → ℂ) (ha : MeasurableSet A)
    (hi : InjOn (quadraticMap c) A) (he : quadraticMap c '' A = S)
    (hj : ∀ w : ℂ, HasFDerivAt (quadraticMap c) (jac w) w ∧
      |(jac w).det| = ‖2 * w‖^2) :
    mass H S = ∫ w in A, ‖2 * w‖^2 * ‖H (quadraticMap c w)‖ := by
  -- BEGIN PROOF
  rw [mass, ← he, integral_image_eq_integral_abs_det_fderiv_smul volume ha
    (fun w _ ↦ (hj w).1.hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun ha
  intro w _
  simp only [(hj w).2, smul_eq_mul]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
