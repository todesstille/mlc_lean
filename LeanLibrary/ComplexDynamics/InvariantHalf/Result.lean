module

public import LeanLibrary.ComplexDynamics.InvariantHalf.Range
public import LeanLibrary.ComplexDynamics.InvariantHalf.Radians
public import LeanLibrary.ComplexDynamics.InvariantHalf.Stationary
public import LeanLibrary.ComplexDynamics.InvariantHalf.Interval
public import LeanLibrary.ComplexDynamics.InvariantHalf.Stability
public import LeanLibrary.ComplexDynamics.InvariantHalf.Strict

public section
noncomputable section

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

variable {S A : Set ℂ} {u v : ℂ} {n : ℕ}

theorem fixed_on_half (hr : OrderReturn S u n) (hn : 0 < n) (hu : periodicDirection n u)
    (hs : ∀ z ∈ S, ‖z‖ = 1) (hi : A ⊆ S) (hm : MapsTo (squareIter n) A A)
    (hh : ∀ a ∈ A, ∀ b ∈ A, oneHalf (position u a) (position u b)) :
    ∀ z ∈ A, squareIter n z = z := by
  let f := fun z => 2*Real.pi*position u z
  have hb : ∀ z ∈ A, 0 ≤ f z ∧ f z < 2*Real.pi := fun _ hz => radian_range hu.1 (hs _ (hi hz))
  have hd : 1 < (2:ℝ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  have he : ∀ z ∈ A, angularStep (2^n) (f z) (f (squareIter n z)) := by
    intro z hz
    simpa only [hu.2] using position_power hu.1 (hs _ (hi hz)) n
  have hf := no_strict_motion hd hm hb he (ordered_radians hr hi hh)
  intro z hz
  exact position_injective hu.1 (hs _ (hi (hm hz))) (hs _ (hi hz))
    (mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity) (hf z hz))

theorem fixed_interval (hr : OrderReturn S u n) (hn : 0 < n) (hu : periodicDirection n u)
    (hs : ∀ z ∈ S, ‖z‖ = 1) (hm : MapsTo (squareIter n) S S) (hv : v ∈ S)
    (he : squareIter n v = v) : ∀ w ∈ halfInterval S u v, squareIter n w = w :=
  fixed_on_half hr hn hu hs (fun _ hw => hw.1)
    (interval_forward hr hm hu.1 hs hv he) within_one_half

end LeanLibrary.InvariantHalf
