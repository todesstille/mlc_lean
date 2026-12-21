module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem unit_error {d u : ℂ} {R : ℝ} (hd : 3/4 ≤ ‖d‖)
    (h : ‖u - d⁻¹‖ ≤ 4/R) : ‖u-1‖ ≤ 4/R + 2 * ‖d-1‖ := by
  -- BEGIN PROOF
  have hn : 0 < ‖d‖ := by linarith
  have hd₀ : d ≠ 0 := norm_pos_iff.mp hn
  have he : d⁻¹ - 1 = (1 - d) / d := by
    field_simp [hd₀]
  have hi : ‖d⁻¹ - 1‖ ≤ 2 * ‖d - 1‖ := by
    rw [he, norm_div, norm_sub_rev (1 : ℂ) d]
    apply (div_le_iff₀ hn).2
    have hmul := mul_le_mul_of_nonneg_right hd (norm_nonneg (d - 1))
    nlinarith [norm_nonneg (d - 1)]
  exact (norm_sub_le_norm_sub_add_norm_sub u d⁻¹ 1).trans (add_le_add h hi)
  -- END PROOF

end LeanLibrary.AbelDistortion
