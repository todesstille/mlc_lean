module

public import LeanLibrary.ComplexDynamics.BoundaryHalves.Defs

public section

namespace LeanLibrary.BoundaryHalves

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

theorem boundary_conflict {g : ℂ → ℂ} {c x y v w : ℂ} {U : Set ℂ} (hr : Room c U)
    (hz : (0:ℂ) ∈ U) (hx : x ∈ frontier U) (hy : y ∈ frontier U)
    (hn : x ≠ y) (hm : -x ≠ y) (h : Cut c g y v w)
    (hi : x ∈ raySector g y w v) (hj : -x ∈ raySector g y v w) : False := by
  -- BEGIN PROOF
  have hleft := same_side_frontier hr (cut_reverse h) hy hx hn hi
  have hright := same_side_frontier hr h hy (critical_symmetry hr hz hx) hm hj
  exact Set.disjoint_left.mp (sector_disjoint g y v w) (hright hz) (hleft hz)
  -- END PROOF

end LeanLibrary.BoundaryHalves
