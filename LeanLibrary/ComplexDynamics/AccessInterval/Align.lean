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

theorem align_lift {a b t : ℝ} (ha : a < b) (hb : b-a < 1/2) (ht : |a-t| < 1/2)
    (he : direction t = direction b) : t = b := by
  -- BEGIN PROOF
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  let m := min t b
  have ht' : t - m ∈ Ico 0 1 := by
    have hm : t - 1 < m := lt_min (by linarith) (by linarith)
    exact ⟨sub_nonneg.mpr (min_le_left t b), by linarith⟩
  have hb' : b - m ∈ Ico 0 1 := by
    have hm : b - 1 < m := lt_min (by linarith) (by linarith)
    exact ⟨sub_nonneg.mpr (min_le_right t b), by linarith⟩
  have he' : direction (t - m) = direction (b - m) := by
    rw [angle_ratio, angle_ratio, he]
  have h := position_unique ht' hb' he'
  linarith
  -- END PROOF

end LeanLibrary.AccessInterval
