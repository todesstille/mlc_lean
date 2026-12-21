module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem undo_centering {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/10)
    (hn : (81/16 : ℂ) - w ≠ 0) (h : ‖centered w‖ ≤ 8/9 * r) : ‖w - 1‖ ≤ 4*r := by
  -- BEGIN PROOF
  rw [centered, norm_div] at h
  have hdiv := (div_le_iff₀ (norm_pos_iff.mpr hn)).mp h
  have hden : ‖(81/16 : ℂ) - w‖ ≤ 65/16 + ‖w - 1‖ := by
    rw [show (81/16 : ℂ) - w = (65/16 : ℂ) - (w - 1) by ring]
    have hn' : ‖(65/16 : ℂ)‖ = 65/16 := by rw [norm_div]; norm_num
    simpa only [hn'] using norm_sub_le (65/16 : ℂ) (w - 1)
  have hprod := hdiv.trans (mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 8/9*r))
  have hmix := mul_le_mul_of_nonneg_right hr' (norm_nonneg (w - 1))
  nlinarith only [hprod, hmix, hr]
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
