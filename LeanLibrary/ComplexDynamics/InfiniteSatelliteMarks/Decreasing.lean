module

public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Defs

public section

namespace LeanLibrary.InfiniteSatelliteMarks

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

theorem body_antitone {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i) :
    Antitone (sectorBody S) := by
  -- BEGIN PROOF
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · intro z hz
    have hz' := deeper_body h S hlt hz
    exact ⟨hz'.1, subset_closure hz'.2⟩
  · exact subset_rfl
  -- END PROOF

end LeanLibrary.InfiniteSatelliteMarks
