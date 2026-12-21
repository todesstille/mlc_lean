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

theorem inverse_on {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) :
    InvOn (diskCoord g) (externalPoint g) puncturedBall (outside c) := by
  -- BEGIN PROOF
  exact h.bijective.invOn_invFunOn
  -- END PROOF

end LeanLibrary.ExternalCoordinate
