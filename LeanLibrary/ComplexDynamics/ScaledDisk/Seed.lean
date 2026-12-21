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

theorem step_seed {c z : ℂ} (hz : z ∈ seedDisk) (he : ‖radiusStep c z‖ = basinRadius c * ‖z‖^2) :
    radiusStep c z ∈ seedDisk := by
  -- BEGIN PROOF
  have hs : ‖z ^ 2‖ < (1 : ℝ) / 32 := mem_ball_zero_iff.mp (seed_invariant hz).2
  apply mem_ball_zero_iff.mpr
  rw [norm_pow] at hs
  rw [he]
  exact (mul_le_of_le_one_left (sq_nonneg ‖z‖) (basin_range c).2).trans_lt hs
  -- END PROOF

end LeanLibrary.ScaledDisk
