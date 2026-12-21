module

public import LeanLibrary.ComplexDynamics.RootAccess.Defs

public section

namespace LeanLibrary.RootAccess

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
open LeanLibrary.BoundaryArcGap
open LeanLibrary.FiniteAngularArc
open LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParabolicRoots
open LeanLibrary.CanonicalRays

theorem periodic_fiber {g : ℂ → ℂ} {c y : ℂ} {n : ℕ} (h : RayModel c g)
    (he : (quadraticMap c)^[n] y = y) : MapsTo (squareIter n) (allAccess g y) (allAccess g y) := by
  -- BEGIN PROOF
  simpa only [he] using point_iterate (x := y) h n
  -- END PROOF

end LeanLibrary.RootAccess
