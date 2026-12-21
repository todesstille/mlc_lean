module

public import LeanLibrary.ComplexDynamics.SatelliteTower.Defs

public section

namespace LeanLibrary.SatelliteTower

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

theorem next_closure {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (S : ∀ i, LevelSector p H θ r i) (i : ℕ) (hi : r (i+1) ∈ sectorOpen S i) :
    closure (sectorOpen S (i+1)) ⊆ sectorOpen S i := by
  -- BEGIN PROOF
  exact wake_nesting (S i).data.wake (S (i + 1)).data.wake hi
  -- END PROOF

end LeanLibrary.SatelliteTower
