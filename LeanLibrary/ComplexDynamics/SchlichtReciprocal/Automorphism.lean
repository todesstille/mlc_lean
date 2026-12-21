module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem centered_bound {w : ℂ} (h : ‖w‖ ≤ 9/4) : ‖centered w‖ ≤ 4/9 := by
  -- BEGIN PROOF
  have hsq : ‖w‖ ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h 2
  have heq : ‖(81 / 16 : ℂ) - w‖ ^ 2 = (9 / 4 : ℝ) ^ 2 * ‖w - 1‖ ^ 2 +
      (81 / 16 - 1) * (81 / 16 - ‖w‖ ^ 2) := by
    rw [show (81 / 16 : ℂ) = ((81 / 16 : ℝ) : ℂ) by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hrem : 0 ≤ (81 / 16 - 1) * (81 / 16 - ‖w‖ ^ 2) := by
    apply mul_nonneg (by norm_num)
    linarith
  have hbound : (9 / 4 : ℝ) * ‖w - 1‖ ≤ ‖(81 / 16 : ℂ) - w‖ := by
    by_contra! hlt
    have hstrict := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [mul_pow, heq] at hstrict
    linarith
  rw [centered, norm_div]
  by_cases hden : ‖(81 / 16 : ℂ) - w‖ = 0
  · rw [hden, div_zero]
    norm_num
  · apply (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hden))).mpr
    linarith
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
