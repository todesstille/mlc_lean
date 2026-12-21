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

theorem sector_period {n m : ℕ} {J : Set ℂ} {θ : ℚ} {r x : ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (h : SectorData n m J θ r x a b f) :
    ∀ d ∈ closedWake a b r, minimalPeriod (quadraticMap d) (f d) = n ∧
      (d = r ∨ 1 < ‖deriv ((quadraticMap d)^[n]) (f d)‖) := by
  -- BEGIN PROOF
  intro d hd
  rw [wake_formula h.wake] at hd
  rcases Set.mem_insert_iff.mp hd with he | hd
  · subst d
    exact ⟨h.branch.exactPeriod r (mem_insert _ _), Or.inl rfl⟩
  · exact ⟨h.branch.exactPeriod d (mem_insert_of_mem _ hd.2),
      Or.inr (h.branch.repelling d hd.2)⟩
  -- END PROOF

end LeanLibrary.SatelliteSector
