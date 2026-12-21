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

theorem choose_steps {p : ℕ → ℕ} {θ : ℕ → ℚ} {J : Set ℂ}
    (h0 : IsHypComponent (p 0) J) (hp : ∀ i, p (i+1) = p i * (θ i).den)
    (he : ∀ i H, IsHypComponent (p i) H → ∃! y, Step (p i) (θ i).den H (θ i) y) :
    ∃ (H : ℕ → Set ℂ) (r : ℕ → ℂ), H 0 = J ∧ ∀ i, Step (p i) (θ i).den (H i) (θ i) (H (i+1),r i) := by
  -- BEGIN PROOF
  let next (i : ℕ) (s : {H : Set ℂ // IsHypComponent (p i) H}) :=
    (he i s.val s.property).exists.choose
  have hnext (i : ℕ) (s : {H : Set ℂ // IsHypComponent (p i) H}) :
      Step (p i) (θ i).den s.val (θ i) (next i s) :=
    (he i s.val s.property).exists.choose_spec
  let states : ∀ i, {H : Set ℂ // IsHypComponent (p i) H} :=
    Nat.rec ⟨J, h0⟩ (fun i s => ⟨(next i s).1, (hp i).symm ▸ (hnext i s).1⟩)
  exact ⟨fun i => (states i).val, fun i => (next i (states i)).2, rfl,
    fun i => hnext i (states i)⟩
  -- END PROOF

end LeanLibrary.RationalSatelliteChains
