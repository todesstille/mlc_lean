module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem reciprocal_difference {z y : ℂ} (hz : z ≠ 0) (he : ‖z / y - 1‖ ≤ 4 * ‖z‖) :
    ‖y⁻¹ - z⁻¹‖ ≤ 4 := by
  -- BEGIN PROOF
  have hf : z * (y⁻¹ - z⁻¹) = z / y - 1 := by
    rw [mul_sub, ← div_eq_mul_inv, mul_inv_cancel₀ hz]
  rw [← hf, norm_mul, mul_comm (4 : ℝ) ‖z‖] at he
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp he
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
