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

theorem main_unique {θ : ℕ → ℚ} {y z : (ℕ → Set ℂ) × (ℕ → ℂ)} (h : FromMain θ y) (k : FromMain θ z)
    (hu : y.1 0 = z.1 0 → y.1 = z.1 ∧ y.2 = z.2) : y = z := by
  -- BEGIN PROOF
  obtain ⟨h₁, h₂⟩ := hu (h.1.trans k.1.symm)
  exact Prod.ext h₁ h₂
  -- END PROOF

end LeanLibrary.RationalSatelliteChains
