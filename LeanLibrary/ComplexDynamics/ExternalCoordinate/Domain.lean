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

theorem coord_maps {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) :
    MapsTo (diskCoord g) (outside c) puncturedBall := by
  -- BEGIN PROOF
  exact h.bijective.surjOn.mapsTo_invFunOn
  -- END PROOF

end LeanLibrary.ExternalCoordinate
