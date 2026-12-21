module

public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Defs

public section

namespace LeanLibrary.FiniteAngularArc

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

theorem half_coordinates {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : 0 < position u v) (hn : position u v ≠ 1/2) :
    ∃ a b r : ℝ, a < b ∧ b < a+1 ∧ (r = a ∨ r = b) ∧ direction r = u ∧
      ∀ t ∈ Ioo a b, withinHalf (position u (direction t)) (position u v) := by
  -- BEGIN PROOF
  obtain ⟨s, hs⟩ := lift_unit hu
  let d := position u v
  have hd : d < 1 := (position_spec hu hv).1.2
  have hcoord (t : ℝ) (hst : s ≤ t) (ht : t < s + 1) :
      position u (direction t) = t - s := by
    have hab : |s - t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← hs, position_lifts hab, if_pos hst]
  rcases lt_or_gt_of_ne hn with hsmall | hlarge
  · refine ⟨s, s + d, s, by linarith [show 0 < d from hp], by linarith,
      Or.inl rfl, hs, ?_⟩
    rintro t ⟨ht₁, ht₂⟩
    have ht : t < s + 1 := ht₂.trans (by linarith)
    rw [hcoord t ht₁.le ht]
    exact Or.inl ⟨by linarith, hsmall⟩
  · have hs' : direction (s + 1) = u := by
      simpa only [Int.cast_one, hs] using direction_periodic s (1 : ℤ)
    refine ⟨s + d, s + 1, s + 1, by linarith, by linarith [show 0 < d from hp],
      Or.inr rfl, hs', ?_⟩
    rintro t ⟨ht₁, ht₂⟩
    have hst : s ≤ t := by linarith [show 0 < d from hp]
    rw [hcoord t hst ht₂]
    exact Or.inr ⟨hlarge, by linarith⟩
  -- END PROOF

end LeanLibrary.FiniteAngularArc
