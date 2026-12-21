module

public import LeanLibrary.ComplexDynamics.CharacteristicPair.Defs

public section

namespace LeanLibrary.CharacteristicPair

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
open LeanLibrary.NeutralGap
open LeanLibrary.PeriodicSpacing LeanLibrary.PeriodicParameterPair

theorem chord_excludes {n : ℕ} {a b : ℝ} {c x y u v : ℂ}
    (h : LeastChord c x n a b) (hc : Parabolic n c) (hn : 1 < n) (hy : UnitTime c y n)
    (hu : u ∈ allAccess (seriesAt c) y) (hv : v ∈ allAccess (seriesAt c) y) :
    ∀ t ∈ Ioo a b, direction t ≠ u ∧ direction t ≠ v := by
  -- BEGIN PROOF
  intro t ht
  have hnmem := neutral_gap hc hn h hy ht
  exact ⟨fun he => hnmem (he.symm ▸ hu), fun he => hnmem (he.symm ▸ hv)⟩
  -- END PROOF

end LeanLibrary.CharacteristicPair
