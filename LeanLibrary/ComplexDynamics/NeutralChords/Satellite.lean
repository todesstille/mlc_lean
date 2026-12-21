module

public import LeanLibrary.ComplexDynamics.NeutralChords.Defs

public section

namespace LeanLibrary.NeutralChords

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

theorem satellite_accesses {n : ℕ} {c x : ℂ} (h : Parabolic n c) (hx : UnitTime c x n)
    (hm : minimalPeriod (quadraticMap c) x ≠ n) (hr : RayModel c (seriesAt c)) : TwoAccess c x := by
  -- BEGIN PROOF
  let p := minimalPeriod (quadraticMap c) x
  have hp0 : IsPeriodicPt (quadraticMap c) n x := hx.2.1
  have hp : 0 < p := hp0.minimalPeriod_pos hx.1
  have hpn : p < n := lt_of_le_of_ne (Nat.le_of_dvd hx.1 hp0.minimalPeriod_dvd) hm
  obtain ⟨hne, _, _, hex⟩ := parabolic_all_angles h hx
  obtain ⟨u, hu⟩ := hne
  have hv := point_iterate hr p hu
  have hfix : (quadraticMap c)^[p] x = x := iterate_minimalPeriod
  rw [hfix] at hv
  exact ⟨u, squareIter p u, hu, hv, ((hex u hu).2 p hp hpn).symm⟩
  -- END PROOF

end LeanLibrary.NeutralChords
