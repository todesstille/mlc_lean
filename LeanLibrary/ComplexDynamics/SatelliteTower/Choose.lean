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

theorem select_sector {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (i : ℕ) (hp : 0 < p i) :
    Nonempty (LevelSector p H θ r i) := by
  -- BEGIN PROOF
  obtain ⟨m, x, a, b, f, hm, hs⟩ :=
    sector_of_step hp (h.large i) (angle_order (θ i)) (h.attaches i)
  exact ⟨⟨m, x, a, b, f, (h.periods i).trans hm, hs⟩⟩
  -- END PROOF

end LeanLibrary.SatelliteTower
