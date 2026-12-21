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

theorem target_strict (c : ℂ) {z : ℂ} (hz : z ∈ puncturedBall) : potential c 0 < targetHeight c z := by
  -- BEGIN PROOF
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hz.2)
  unfold targetHeight
  linarith [Real.log_neg hp hn]
  -- END PROOF

end LeanLibrary.ScaledDisk
