module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Defs

public section

namespace LeanLibrary.DynamicalRays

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
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit

theorem direction_mul (θ : ℝ) (d : ℕ) : direction (d * θ) = direction θ ^ d := by
  -- BEGIN PROOF
  rw [direction, direction, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring
  -- END PROOF

end LeanLibrary.DynamicalRays
