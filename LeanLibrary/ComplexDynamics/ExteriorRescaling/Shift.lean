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

theorem rescale_shift {g H L : ℂ → ℂ} {c z : ℂ} {T : ℝ} (h : ExteriorChart c g)
    (hd : Doubling T (transport g H) L) (hz : z ∈ collar T)
    (ho : H (externalPoint g z) ∈ outside c) :
    rescale g z (relativeShift L z) = H (externalPoint g z) := by
  -- BEGIN PROOF
  rw [rescale, rescaledArg, shift_identity hd hz]
  exact (inverse_on h).2 ho
  -- END PROOF

end LeanLibrary.ExteriorRescaling
