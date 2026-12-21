module

public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Defs

public section

namespace LeanLibrary.RationalSatelliteChains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays
open LeanLibrary.SatelliteSector
open LeanLibrary.NestedWakes
open LeanLibrary.SatelliteTower
open LeanLibrary.DecreasingContinua
open LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.CardioidPortrait

theorem fixed_locus : hyperbolicOfPeriod 1 = mainCardioid := by
  -- BEGIN PROOF
  ext c
  rw [mem_mainCardioid_iff_exists_isAttractingFixedPt]
  constructor
  · rintro ⟨z, hz, hm⟩
    exact ⟨z, minimalPeriod_eq_one_iff_isFixedPt.mp hz.2.2,
      differentiableAt_quadraticMap c z, by simpa only [Dynamics.periodicMultiplier_one] using hm⟩
  · rintro ⟨z, hz, _, hm⟩
    have hp := minimalPeriod_eq_one_iff_isFixedPt.mpr hz
    have hf := isPeriodicPt_minimalPeriod (quadraticMap c) z
    rw [hp] at hf
    exact ⟨z, ⟨by decide, hf, hp⟩, by simpa only [Dynamics.periodicMultiplier_one] using hm⟩
  -- END PROOF

end LeanLibrary.RationalSatelliteChains
