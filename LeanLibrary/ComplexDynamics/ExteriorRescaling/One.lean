module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem rescale_one (g : ℂ → ℂ) (z : ℂ) : rescale g z 1 = externalPoint g z := by
  -- BEGIN PROOF
  simp [rescale, rescaledArg]
  -- END PROOF

end LeanLibrary.ExteriorRescaling
