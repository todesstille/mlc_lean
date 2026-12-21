module

public import LeanLibrary.ComplexDynamics.AccessInterval.Direction
public import LeanLibrary.ComplexDynamics.AccessInterval.Spread
public import LeanLibrary.ComplexDynamics.AccessInterval.Origin
public import LeanLibrary.ComplexDynamics.AccessInterval.Align
public import LeanLibrary.ComplexDynamics.AccessInterval.Convex
public import LeanLibrary.ComplexDynamics.AccessInterval.Enlarge

public section
noncomputable section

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

theorem access_interval {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ}
    (h : RayEnd c g (direction a) x) (k : RayEnd c g (direction b) x)
    (hx : x ≠ 0) (ha : a < b) (hb : b-a < 1/2) :
    ShortSet (allAccess g x ∪ direction '' Icc a b) := by
  have he : ∀ v ∈ allAccess g x, direction (liftedAccess g x a v) = v :=
    fun _ hv => lifted_direction h ⟨h.chart,hv.1,hv.2⟩ hx
  have hs := lifted_spread h.chart hx a
  have hi := lift_origin h
  have hm : liftedAccess g x a (direction b) ∈ accessLifts g x a :=
    ⟨_,⟨k.unit,k.landing⟩,rfl⟩
  have ht := align_lift ha hb (hs _ hi _ hm) (lifted_direction h k hx)
  rw [ht] at hm
  exact ⟨_,cover_lifts he,interval_spread hi hm hs⟩

end LeanLibrary.AccessInterval
