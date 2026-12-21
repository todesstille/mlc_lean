module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer

theorem depth_continuous : ContinuousOn depth puncturedBall := by
  -- BEGIN PROOF
  have hn : ∀ z ∈ puncturedBall, ‖z‖ ≠ 0 := fun _ hz => norm_ne_zero_iff.mpr hz.2
  exact (continuous_norm.continuousOn.log hn).neg
  -- END PROOF

end LeanLibrary.ExteriorCollar
