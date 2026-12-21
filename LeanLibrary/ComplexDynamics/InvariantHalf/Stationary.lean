module

public import LeanLibrary.ComplexDynamics.InvariantHalf.Defs

public section

namespace LeanLibrary.InvariantHalf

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

theorem no_strict_motion {S : Set ℂ} {F : ℂ → ℂ} {f : ℂ → ℝ} {D : ℝ}
    (hd : 1 < D) (hm : MapsTo F S S) (hb : ∀ x ∈ S, 0 ≤ f x ∧ f x < 2*Real.pi)
    (hs : ∀ x ∈ S, angularStep D (f x) (f (F x)))
    (ho : ∀ x ∈ S, ∀ y ∈ S, f x < f y → f (F x) < f (F y)) :
    ∀ x ∈ S, f (F x) = f x := by
  -- BEGIN PROOF
  intro x hx
  have hn := expanding_trajectory hd hm hb hs hx
  rcases lt_trichotomy (f (F x)) (f x) with hlt | he | hgt
  · exact (hn (Or.inr (decreasing_orbit hm ho hx hlt))).elim
  · exact he
  · exact (hn (Or.inl (increasing_orbit hm ho hx hgt))).elim
  -- END PROOF

end LeanLibrary.InvariantHalf
