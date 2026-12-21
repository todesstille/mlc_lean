module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem disk_square {z : ℂ} (hz : z ∈ unitBall) : z^2 ∈ unitBall := by
  -- BEGIN PROOF
  have hz' := mem_ball_zero_iff.mp hz
  apply mem_ball_zero_iff.mpr
  rw [norm_pow, pow_two]
  exact (mul_le_mul_of_nonneg_left hz'.le (norm_nonneg z)).trans_lt (by simpa using hz')
  -- END PROOF

end LeanLibrary.DiskRadical
