module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem polar_bound {a b w : ℂ} {t r : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hw : t*r ≤ ‖w - a‖) :
    ‖polar a b w‖ ≤ (1/r^2 + ‖b‖/r) / t^2 := by
  -- BEGIN PROOF
  have htr : 0 < t * r := mul_pos ht hr
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hsquare : (t * r) ^ 2 ≤ ‖w - a‖ ^ 2 := pow_le_pow_left₀ htr.le hw 2
  have hlinear : t ^ 2 * r ≤ ‖w - a‖ :=
    (mul_le_mul_of_nonneg_right ht2 hr.le).trans hw
  calc
    ‖polar a b w‖ ≤ 1 / ‖w - a‖ ^ 2 + ‖b‖ / ‖w - a‖ := by
      rw [polar]
      calc
        _ ≤ ‖(1 : ℂ) / (w - a) ^ 2‖ + ‖b / (w - a)‖ := norm_add_le _ _
        _ = _ := by rw [norm_div (1 : ℂ), norm_div b, norm_one, norm_pow]
    _ ≤ 1 / (t * r) ^ 2 + ‖b‖ / (t ^ 2 * r) :=
      add_le_add (div_le_div_of_nonneg_left zero_le_one (pow_pos htr 2) hsquare)
        (div_le_div_of_nonneg_left (norm_nonneg b) (mul_pos (pow_pos ht 2) hr) hlinear)
    _ = _ := by
      field_simp [ht.ne', hr.ne']
  -- END PROOF

end LeanLibrary.MultiplierRegularity
