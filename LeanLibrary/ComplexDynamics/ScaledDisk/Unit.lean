module

public import LeanLibrary.ComplexDynamics.ScaledDisk.Defs

public section

namespace LeanLibrary.ScaledDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity

theorem step_ball {c z : ℂ} (hz : z ∈ unitBall) (he : ‖radiusStep c z‖ = basinRadius c * ‖z‖^2) :
    radiusStep c z ∈ unitBall ∧ (z ≠ 0 → radiusStep c z ≠ 0) := by
  -- BEGIN PROOF
  obtain ⟨hr, hrle⟩ := basin_range c
  have hs : ‖z‖^2 < 1 := by
    simpa only [norm_pow] using mem_ball_zero_iff.mp (disk_square hz)
  constructor
  · apply mem_ball_zero_iff.mpr
    rw [he]
    exact (mul_le_mul_of_nonneg_right hrle (sq_nonneg ‖z‖)).trans_lt (by simpa using hs)
  · intro hn hnstep
    have hp : 0 < basinRadius c * ‖z‖^2 := mul_pos hr (pow_pos (norm_pos_iff.mpr hn) 2)
    rw [← he, hnstep, norm_zero] at hp
    exact (lt_irrefl _ hp)
  -- END PROOF

end LeanLibrary.ScaledDisk
