module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem disk_description {w : ℂ} : w ∈ petal ↔ w ≠ 0 ∧ w ∈ closedBall (-2/27 : ℂ) (2/27) := by
  -- BEGIN PROOF
  by_cases hw : w = 0
  · subst w
    norm_num [petal, height]
  rw [and_iff_right hw]
  have hInv : (-w / 2)⁻¹ = -(2 * w⁻¹) := by
    rw [inv_div, div_eq_mul_inv, inv_neg, mul_neg]
  have hheight : height w = -2 * w.re / ‖w‖^2 := by
    rw [height, hInv, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, inv_re, ← Complex.sq_norm]
    ring
  have hsq (u : ℂ) : ‖u‖^2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcenter : (-2/27 : ℂ) = ((-2/27 : ℝ) : ℂ) := by norm_num
  change 27/2 ≤ height w ↔ w ∈ closedBall (-2/27 : ℂ) (2/27)
  rw [hheight, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) 2), mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2/27), hsq, hsq, hcenter,
    sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith only [h]
  -- END PROOF

end LeanLibrary.CriticalPetal
