module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem reciprocal_scale {d u : ℂ} {R : ℝ} (hr : 0 < R) (hd : d ≠ 0)
    (h : ‖d * u - 1‖ ≤ 4 * ‖d / (R:ℂ)‖) : ‖u - d⁻¹‖ ≤ 4 / R := by
  -- BEGIN PROOF
  have he : d * u - 1 = d * (u - d⁻¹) := by rw [mul_sub, mul_inv_cancel₀ hd]
  rw [he, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h
  have hh : ‖d‖ * ‖u - d⁻¹‖ ≤ ‖d‖ * (4 / R) := by
    rw [← mul_div_assoc, mul_comm ‖d‖ 4, mul_div_assoc]
    exact h
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hd)
  -- END PROOF

end LeanLibrary.AbelDistortion
