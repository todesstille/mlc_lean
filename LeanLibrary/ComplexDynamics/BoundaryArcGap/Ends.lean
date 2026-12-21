module

public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Defs

public section

namespace LeanLibrary.BoundaryArcGap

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
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.AccessInterval
open LeanLibrary.RoomAngles
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder
open LeanLibrary.InvariantHalf
open LeanLibrary.TrappedReturn
open LeanLibrary.CriticalSymmetry
open LeanLibrary.BoundaryHalves

theorem arc_outside {g : ℂ → ℂ} {c : ℂ} {S U : Set ℂ} (ht : ContinuousLanding c g)
    (hr : Room c U) (hi : S ⊆ directionsCircle) (hd : Disjoint S (roomAngles g U)) :
    traceRay g '' S ⊆ filled c ∧ ∀ z ∈ traceRay g '' S, z ∉ closure U := by
  -- BEGIN PROOF
  have hj : traceRay g '' S ⊆ juliaBoundary c := by
    rw [← ht.image]
    exact image_mono hi
  refine ⟨hj.trans (filled_compact c).isClosed.frontier_subset, ?_⟩
  rintro z ⟨u, hu, rfl⟩ hc
  have hn : traceRay g u ∉ U := fun h =>
    (room_boundary_filled hr).2 _ h (hj ⟨u, hu, rfl⟩)
  have he : traceRay g u ∈ frontier U := by
    rw [hr.opened.frontier_eq]
    exact ⟨hc, hn⟩
  have hu' := mem_sphere_zero_iff_norm.mp (hi hu)
  exact Set.disjoint_left.mp hd hu ⟨traceRay g u, he, hu', ht.landing u hu'⟩
  -- END PROOF

end LeanLibrary.BoundaryArcGap
