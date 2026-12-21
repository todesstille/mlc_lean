module

public import LeanLibrary.ComplexDynamics.CriticalSymmetry.Defs

public section

namespace LeanLibrary.CriticalSymmetry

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

theorem same_side_frontier {g : ℂ → ℂ} {c x y u v : ℂ} {U : Set ℂ} (hr : Room c U)
    (h : Cut c g y u v) (hy : y ∈ frontier U) (hx : x ∈ frontier U) (hn : x ≠ y)
    (hs : x ∈ raySector g y u v) : U ⊆ raySector g y u v := by
  -- BEGIN PROOF
  have hyU : y ∉ U := by
    rw [hr.opened.frontier_eq] at hy
    exact hy.2
  obtain ⟨z, hz⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx) _
    ((sector_is_open h.pair).mem_nhds hs)
  obtain ⟨d, hd⟩ := cut_width h
  exact stay_in_side h hd hr.connected.isPreconnected hr.inside hyU hz.2 hz.1
  -- END PROOF

end LeanLibrary.CriticalSymmetry
