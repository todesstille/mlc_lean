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

theorem interval_spread {T : Set ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (ht : ∀ r ∈ T, ∀ s ∈ T, |r-s| < 1/2) :
    ∀ r ∈ T ∪ Icc a b, ∀ s ∈ T ∪ Icc a b, |r-s| < 1/2 := by
  -- BEGIN PROOF
  have hcross (r : ℝ) (hr : r ∈ T) (s : ℝ) (hs : s ∈ Icc a b) :
      |r - s| < 1 / 2 := by
    have hl := (abs_lt.mp (ht r hr b hb)).1
    have hu := (abs_lt.mp (ht r hr a ha)).2
    exact abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  intro r hr s hs
  rcases hr with hr | hr
  · rcases hs with hs | hs
    · exact ht r hr s hs
    · exact hcross r hr s hs
  · rcases hs with hs | hs
    · rw [abs_sub_comm]
      exact hcross s hs r hr
    · have hba := (abs_lt.mp (ht b hb a ha)).2
      exact abs_lt.mpr ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩
  -- END PROOF

end LeanLibrary.AccessInterval
