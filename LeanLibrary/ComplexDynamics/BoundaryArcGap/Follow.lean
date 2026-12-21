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

theorem follow_external_set {g : ℂ → ℂ} {c u v y : ℂ} {U E : Set ℂ} (hr : Room c U)
    (hy : y ∈ frontier U) (h : Cut c g y u v) (he : IsPreconnected E)
    (hi : E ⊆ filled c) (hd : ∀ z ∈ E, z ∉ closure U)
    (hm : (E ∩ raySector g y u v).Nonempty) : E ⊆ raySector g y u v := by
  -- BEGIN PROOF
  obtain ⟨d, hw⟩ := cut_width h
  obtain ⟨z, hz, hz'⟩ := hm
  exact stay_in_side h hw he hi (fun hy' => hd y hy' (frontier_subset_closure hy)) hz hz'
  -- END PROOF

end LeanLibrary.BoundaryArcGap
