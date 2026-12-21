module

public import LeanLibrary.ComplexDynamics.InvariantScale.Defs

public section

namespace LeanLibrary.InvariantScale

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

theorem band_compact (T : ℝ) : IsCompact (midBand T) := by
  -- BEGIN PROOF
  have hl : IsClosed {z : ℂ | Real.exp (-(T/2)) ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hr : IsClosed {z : ℂ | ‖z‖ ≤ Real.exp (-(T/4))} :=
    isClosed_le continuous_norm continuous_const
  exact (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (hl.inter hr)
    (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  -- END PROOF

end LeanLibrary.InvariantScale
