module

public import LeanLibrary.ComplexDynamics.AccessInterval.Defs

public section

namespace LeanLibrary.AccessInterval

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

theorem cover_lifts {g : ℂ → ℂ} {x : ℂ} {a b : ℝ}
    (he : ∀ v ∈ allAccess g x, direction (liftedAccess g x a v) = v) :
    allAccess g x ∪ direction '' Icc a b ⊆ direction '' (accessLifts g x a ∪ Icc a b) := by
  -- BEGIN PROOF
  rintro v (hv | ⟨t, ht, rfl⟩)
  · exact ⟨liftedAccess g x a v, Or.inl ⟨v, hv, rfl⟩, he v hv⟩
  · exact ⟨t, Or.inr ht, rfl⟩
  -- END PROOF

end LeanLibrary.AccessInterval
