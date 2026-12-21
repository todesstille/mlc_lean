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

theorem chains_agree {p : ℕ → ℕ} {θ : ℕ → ℚ} {H J : ℕ → Set ℂ} {r s : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (g : SatelliteChain p J θ s) (h0 : H 0 = J 0) :
    H = J ∧ r = s := by
  -- BEGIN PROOF
  have hcomp (i : ℕ) : IsHypComponent (p i) (H i) := by
    cases i with
    | zero => exact h.initial
    | succ i =>
      rw [h.periods i]
      exact (h.attaches i).1
  have hpairs (i : ℕ) (he : H i = J i) : (H (i + 1), r i) = (J (i + 1), s i) := by
    obtain ⟨y, _, hy⟩ := rational_step (all_positive h i) (h.large i) (hcomp i)
    have hg : Step (p i) (θ i).den (H i) (θ i) (J (i + 1), s i) := by
      rw [he]
      exact g.attaches i
    exact (hy _ (h.attaches i)).trans (hy _ hg).symm
  have hEq : ∀ i, H i = J i := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact congrArg Prod.fst (hpairs i ih)
  exact ⟨funext hEq, funext fun i => congrArg Prod.snd (hpairs i (hEq i))⟩
  -- END PROOF

end LeanLibrary.RationalSatelliteChains
