module

public import LeanLibrary.ComplexDynamics.TransportProjection.Defs

public section

namespace LeanLibrary.TransportProjection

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
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide

theorem boundary_forward {c : ℂ} {U V : Set ℂ} (hu : Room c U) (hv : Room c V)
    (hm : MapsTo (quadraticMap c) U V) : MapsTo (quadraticMap c) (frontier U) (frontier V) := by
  -- BEGIN PROOF
  intro z hz
  have hj : quadraticMap c z ∈ juliaBoundary c := by
    simpa only [Function.iterate_one] using boundary_iterate (boundary_julia c) 1 (hu.boundary hz)
  rw [frontier, hv.opened.interior_eq]
  exact ⟨hm.closure (differentiable_quadraticMap c).continuous (frontier_subset_closure hz),
    fun hV => (room_boundary_filled hv).2 _ hV hj⟩
  -- END PROOF

end LeanLibrary.TransportProjection
