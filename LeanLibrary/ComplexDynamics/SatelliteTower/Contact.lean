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

theorem next_root_inside {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hi : Injective r) (i : ℕ) : r (i+1) ∈ sectorOpen S i := by
  -- BEGIN PROOF
  refine (S i).data.boundary ⟨(h.attaches (i + 1)).2.1.1, ?_⟩
  intro he
  have he' : r (i + 1) = r i := Set.mem_singleton_iff.mp he
  have hn := hi he'
  omega
  -- END PROOF

end LeanLibrary.SatelliteTower
