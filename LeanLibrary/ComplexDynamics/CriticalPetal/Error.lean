module

public import LeanLibrary.ComplexDynamics.CriticalPetal.Defs

public section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

theorem remainder_bound {z : ℂ} (hd : 19/20 ≤ ‖1-z/2‖) (hr : ‖residual z‖ ≤ 23) :
    ‖remainder z‖ ≤ 32 * ‖z‖^2 := by
  -- BEGIN PROOF
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19/20) hd 4
  have hcoef : (23 : ℝ) ≤ 32 * ‖1-z/2‖^4 :=
    (by norm_num : (23 : ℝ) ≤ 32 * (19/20)^4).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hpos : 0 < ‖1-z/2‖^4 := pow_pos ((by norm_num : (0 : ℝ) < 19/20).trans_le hd) _
  rw [remainder, norm_div, norm_mul, Complex.norm_pow, Complex.norm_pow]
  apply (div_le_iff₀ hpos).mpr
  calc
    ‖z‖^2 * ‖residual z‖ ≤ ‖z‖^2 * (32 * ‖1-z/2‖^4) :=
      mul_le_mul_of_nonneg_left (hr.trans hcoef) (sq_nonneg _)
    _ = _ := by ring
  -- END PROOF

end LeanLibrary.CriticalPetal
