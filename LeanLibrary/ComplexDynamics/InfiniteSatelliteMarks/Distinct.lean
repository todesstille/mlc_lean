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

theorem marks_distinct {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i) {K : Set ℂ}
    (hs : ∀ i, MarksOn S i K) {d : ℂ} (hd : d ∈ K) :
    Injective (fun i => (S i).f d) := by
  -- BEGIN PROOF
  intro i j he
  have hi := (hs i).period d hd
  rw [show (S i).f d = (S j).f d from he] at hi
  exact (all_strict h (all_positive h)).injective (hi.symm.trans ((hs j).period d hd))
  -- END PROOF

end LeanLibrary.InfiniteSatelliteMarks
