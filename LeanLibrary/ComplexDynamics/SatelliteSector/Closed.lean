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

theorem portrait_closed {n m : ℕ} {r x : ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (h : WakeData a b m r) (hg : CharacteristicGap r (seriesAt r) x a b m)
    (hf : WakeBranch a b r x n f) :
    ∀ d ∈ closedWake a b r, CharacteristicGap d (seriesAt d) (f d) a b m := by
  -- BEGIN PROOF
  rw [wake_formula h]
  intro d hd
  rcases Set.mem_insert_iff.mp hd with rfl | hd
  · rw [hf.center]
    exact hg
  · obtain ⟨y, hy, _⟩ := gap_in_wake h hd.1 hd.2
    rw [hf.label hd.2, mark_identified h hd.2 hd.1 hy.landing.left.landing]
    exact hy
  -- END PROOF

end LeanLibrary.SatelliteSector
