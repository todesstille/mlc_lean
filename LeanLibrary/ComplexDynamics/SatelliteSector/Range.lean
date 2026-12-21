module

public import LeanLibrary.ComplexDynamics.SatelliteSector.Defs

public section

namespace LeanLibrary.SatelliteSector

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays

theorem sector_range {n m : ℕ} {J : Set ℂ} {θ : ℚ} {r x : ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (h : SectorData n m J θ r x a b f) :
    closedWake a b r ⊆ insert r (openWake a b r) ∧
    closedWake a b r \ {r} ⊆ openWake a b r := by
  -- BEGIN PROOF
  rw [wake_formula h.wake]
  constructor
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hz.2
  · rintro z ⟨hz, hzr⟩
    exact ((Set.mem_insert_iff.mp hz).resolve_left (fun he => hzr (Set.mem_singleton_iff.mpr he))).2
  -- END PROOF

end LeanLibrary.SatelliteSector
