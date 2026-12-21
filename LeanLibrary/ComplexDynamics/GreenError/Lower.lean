module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem lower_log_size (c z : ℂ) : logSize z ≤ potential c z + logCost c := by
  -- BEGIN PROOF
  unfold logSize logCost
  have hc : 2 ≤ 2 + ‖c‖ := le_add_of_nonneg_right (norm_nonneg _)
  by_cases hz : ‖z‖ ≤ 2 + ‖c‖
  · have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖))
      (max_le (by linarith) hz)
    have hpos : 0 ≤ potential c z := Polynomial.dynamicalGreen_nonneg (by simp) z
    linarith
  · have hn : 2 + ‖c‖ < ‖z‖ := lt_of_not_ge hz
    have hz2 : 2 ≤ ‖z‖ := hc.trans hn.le
    have hsq : 2 * ‖c‖ ≤ ‖z‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (norm_nonneg z)]
    have hl := height_lower hz2 hsq
    rw [Real.log_div (by positivity : ‖z‖ ≠ 0) (by norm_num)] at hl
    have hlog : Real.log 2 ≤ Real.log (2 + ‖c‖) := Real.log_le_log (by norm_num) hc
    rw [max_eq_right (by linarith)]
    linarith
  -- END PROOF

end LeanLibrary.GreenError
