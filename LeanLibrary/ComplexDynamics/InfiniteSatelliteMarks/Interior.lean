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

theorem limit_inside {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    wakeLimit S ⊆ mandelbrotSet ∩ sectorOpen S i := by
  -- BEGIN PROOF
  intro d hd
  exact deeper_body h S (Nat.lt_succ_self i) (Set.mem_iInter.mp hd (i + 1))
  -- END PROOF

end LeanLibrary.InfiniteSatelliteMarks
