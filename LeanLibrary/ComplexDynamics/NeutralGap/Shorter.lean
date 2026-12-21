module

public import LeanLibrary.ComplexDynamics.NeutralGap.Defs

public section

namespace LeanLibrary.NeutralGap

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay
open LeanLibrary.PersistentSegment
open LeanLibrary.ParabolicRayMotion
open LeanLibrary.CharacteristicGap LeanLibrary.GapParameters LeanLibrary.GapComponent
open LeanLibrary.CommonParameterTip LeanLibrary.RepellingOrbitTips LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.ParameterRays LeanLibrary.RationalLanding LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParabolicWake
open LeanLibrary.FullPrimaryPortrait LeanLibrary.PrimaryRayPeriod LeanLibrary.PrimitiveAccessPair
open LeanLibrary.PrimitiveDynamicAccess LeanLibrary.RoomSeparation LeanLibrary.RootAccess
open LeanLibrary.OrientedSectors LeanLibrary.MinimumArc LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder LeanLibrary.SectorDoubling LeanLibrary.PeriodicPointAccess
open LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.WindowFrontier LeanLibrary.GapParameters
open LeanLibrary.SectorCuts LeanLibrary.ClosedRay LeanLibrary.BoundaryHalves
open LeanLibrary.CriticalSide

theorem shorter_neutral {n : ℕ} {c x y : ℂ} {a b t s : ℝ}
    (h : LeastChord c x n a b) (hy : UnitTime c y n)
    (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) (hne : s ≠ t)
    (hu : direction t ∈ allAccess (seriesAt c) y) (hv : direction s ∈ allAccess (seriesAt c) y) :
    False := by
  -- BEGIN PROOF
  have hshort {u v : ℝ} (hu' : u ∈ Ioo a b) (hv' : v ∈ Ioo a b) (huv : u < v)
      (huA : direction u ∈ allAccess (seriesAt c) y)
      (hvA : direction v ∈ allAccess (seriesAt c) y) : False := by
    have hvu : v < u + 1 := by linarith [hv'.2, h.arc.upper, hu'.1]
    have hlen : v - u ∈ neutralLengths c n :=
      ⟨y, hy, direction u, huA, direction v, hvA, direction_width huv hvu⟩
    linarith [h.least _ hlen, hu'.1, hv'.2]
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact hshort hs ht hst hv hu
  · exact hshort ht hs hts hu hv
  -- END PROOF

end LeanLibrary.NeutralGap
