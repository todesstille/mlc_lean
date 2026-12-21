module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem model_gain {z : ℂ} (he : (output z)⁻¹ = z⁻¹ + 5 + 49/4*z + remainder z)
    (hp : 19/2 * ‖z‖^2 ≤ z.re) (hr : ‖remainder z‖ ≤ 32 * ‖z‖^2) :
    (z⁻¹).re + 5 ≤ ((output z)⁻¹).re := by
  -- BEGIN PROOF
  have hconst : (49/4 : ℂ) = ((49/4 : ℝ) : ℂ) := by norm_num
  have hre : -‖remainder z‖ ≤ (remainder z).re := (abs_le.mp (abs_re_le_norm _)).1
  rw [he, hconst]
  simp only [add_re, re_ofNat, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  linarith [sq_nonneg ‖z‖]
  -- END PROOF

end LeanLibrary.CriticalPetal
