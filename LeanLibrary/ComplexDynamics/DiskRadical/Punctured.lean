module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem punctured_square {z : ℂ} (hz : z ∈ puncturedBall) : z^2 ∈ puncturedBall := by
  -- BEGIN PROOF
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hz' : z ≠ 0 := fun he ↦ hz.2 (mem_singleton_iff.mpr he)
  refine ⟨mem_ball_zero_iff.mpr ?_, fun he ↦ pow_ne_zero 2 hz' (mem_singleton_iff.mp he)⟩
  rw [norm_pow]
  simpa only [one_pow] using pow_lt_pow_left₀ hn (norm_nonneg z) (by decide : (2 : ℕ) ≠ 0)
  -- END PROOF

end LeanLibrary.DiskRadical
