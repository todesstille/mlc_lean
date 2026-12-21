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

theorem separate_roots {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (S : ∀ i, LevelSector p H θ r i) (hp : StrictMono p) : Injective r := by
  -- BEGIN PROOF
  have hpar (k : ℕ) : Parabolic (p (k + 1)) (r k) :=
    (S k).length.symm ▸ (S k).data.root.2.2
  intro i j he
  exact Nat.add_right_cancel (hp.injective (order_unique (he ▸ hpar i) (hpar j)))
  -- END PROOF

end LeanLibrary.SatelliteTower
