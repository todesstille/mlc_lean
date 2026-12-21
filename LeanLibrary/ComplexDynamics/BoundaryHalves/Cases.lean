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

theorem half_alternatives {r s : ℝ} (hr : r ≠ 1/2) (hs : s ≠ 1/2)
    (h1 : r < 1/2 → 1/2 < s → False) (h2 : s < 1/2 → 1/2 < r → False) :
    oneHalf r s := by
  -- BEGIN PROOF
  rcases lt_or_gt_of_ne hr with hrl | hrg
  · rcases lt_or_gt_of_ne hs with hsl | hsg
    · exact Or.inl ⟨hrl, hsl⟩
    · exact (h1 hrl hsg).elim
  · rcases lt_or_gt_of_ne hs with hsl | hsg
    · exact (h2 hsl hrg).elim
    · exact Or.inr ⟨hrg, hsg⟩
  -- END PROOF

end LeanLibrary.BoundaryHalves
