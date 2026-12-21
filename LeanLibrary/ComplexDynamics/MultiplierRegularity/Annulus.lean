module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem annulus_area (a : ℂ) {t s r : ℝ} (ht : 0 < t) (hs : t ≤ s) (hr : 0 < r) :
    volume.real (ball a (s*r) \ ball a (t*r)) = (s^2 - t^2) * (Real.pi * r^2) := by
  -- BEGIN PROOF
  have hball (u : ℝ) (hu : 0 ≤ u) : volume.real (ball a u) = u ^ 2 * Real.pi := by
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hu]
  have hsub : ball a (t * r) ⊆ ball a (s * r) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right hs hr.le)
  rw [measureReal_sdiff hsub measurableSet_ball measure_ball_ne_top,
    hball _ (mul_nonneg (ht.le.trans hs) hr.le), hball _ (mul_nonneg ht.le hr.le)]
  ring
  -- END PROOF

end LeanLibrary.MultiplierRegularity
