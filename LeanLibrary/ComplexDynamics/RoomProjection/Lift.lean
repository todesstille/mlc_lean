module

public import LeanLibrary.ComplexDynamics.RoomProjection.Defs

public section

namespace LeanLibrary.RoomProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting

theorem gate_to_faces {g : ℂ → ℂ} {c x b : ℂ} {U V : Set ℂ}
    (hu : Room c U) (hv : Room c V) (h : Gate c g U b x) (hb : b ∈ V) :
    Faces c g U V x := by
  -- BEGIN PROOF
  obtain ⟨hx, u, v, hk, hU, hside⟩ := h
  obtain ⟨d, hd⟩ := cut_width hk
  have hn : x ∉ V := fun hxV => (room_boundary_filled hv).2 x hxV (hu.boundary hx)
  exact ⟨hx, u, v, hk, hU, stay_in_side hk hd hv.connected.isPreconnected hv.inside hn hb hside⟩
  -- END PROOF

end LeanLibrary.RoomProjection
