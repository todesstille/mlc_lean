module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem next_bound {c : ℂ} {F G : ℂ → ℂ} (hc : ‖c‖ ≤ 2) (ha : Approx c F)
    {z : ℂ} (hz : z ∈ unitBall) (he : G z ^ 2 = radicand c F z) : ‖G z‖ ≤ 4 := by
  -- BEGIN PROOF
  have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hp : ‖z^2‖ ≤ 1 := by
    simpa only [norm_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz' 2
  have hmem : z^2 ∈ unitBall := by
    apply mem_ball_zero_iff.mpr
    rw [norm_pow]
    simpa only [one_pow] using pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz) (norm_nonneg z)
      (by decide : (2 : ℕ) ≠ 0)
  have hc' : ‖c*z^2‖ ≤ 2 := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul hc hp (norm_nonneg _) (by norm_num)
  have hb := norm_sub_le (F (z^2)) (c*z^2)
  have he' := congrArg norm he
  rw [norm_pow, radicand] at he'
  nlinarith [ha.bounded _ hmem, sq_nonneg (‖G z‖ - 4)]
  -- END PROOF

end LeanLibrary.ExternalApproximants
