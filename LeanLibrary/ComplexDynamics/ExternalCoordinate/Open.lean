module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Defs

public section

namespace LeanLibrary.ExternalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization

theorem punctured_open : IsOpen puncturedBall := by
  -- BEGIN PROOF
  exact isOpen_ball.sdiff isClosed_singleton
  -- END PROOF

end LeanLibrary.ExternalCoordinate
