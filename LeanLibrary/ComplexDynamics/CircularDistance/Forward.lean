module

public import LeanLibrary.ComplexDynamics.CircularDistance.Defs

public section

namespace LeanLibrary.CircularDistance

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
open LeanLibrary.ExternalEscape

theorem lift_position {a b : ℝ} (hl : |a-b| < 1)
    (he : ∀ t ∈ Ico (0:ℝ) 1, direction t = direction b/direction a →
      position (direction a) (direction b) = t) :
    position (direction a) (direction b) = if a ≤ b then b-a else b-a+1 := by
  -- BEGIN PROOF
  have hb := abs_lt.mp hl
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact he _ ⟨sub_nonneg.mpr h, by linarith [hb.1]⟩ (angle_ratio b a)
  · rw [ite_eq_right h]
    refine he _ ⟨by linarith [hb.2], by linarith [lt_of_not_ge h]⟩ ?_
    have hp : direction (b - a + 1) = direction (b - a) := by
      simpa only [Int.cast_one] using direction_periodic (b - a) (1 : ℤ)
    exact hp.trans (angle_ratio b a)
  -- END PROOF

end LeanLibrary.CircularDistance
