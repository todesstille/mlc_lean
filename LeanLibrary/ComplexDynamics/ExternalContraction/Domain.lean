module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem seed_invariant {z : ℂ} (hz : z ∈ seedDisk) : z ∈ unitBall ∧ z^2 ∈ seedDisk := by
  -- BEGIN PROOF
  have hn : ‖z‖ < 1 / 32 := mem_ball_zero_iff.mp hz
  refine ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr ?_⟩
  rw [norm_pow]
  have hs : ‖z‖ ^ 2 < (1 / 32 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hn (norm_nonneg z) (by decide)
  linarith
  -- END PROOF

end LeanLibrary.ExternalContraction
