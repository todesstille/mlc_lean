module

public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Defs

public section

namespace LeanLibrary.SatelliteWakeMark

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters

theorem exact_on_open {m p : ℕ} {a b : ℝ} {r x : ℂ}
    (h : Parabolic (m+1) r) (ht : UnitTime r x (m+1)) (hp : minimalPeriod (quadraticMap r) x = p)
    (hg : CharacteristicGap r (seriesAt r) x a b m) (hw : WakeData a b m r) :
    AnalyticOnNhd ℂ (wakeMark a) (openWake a b r) ∧
      ∀ d ∈ openWake a b r, minimalPeriod (quadraticMap d) (wakeMark a d) = p ∧
        1 < ‖deriv ((quadraticMap d)^[p]) (wakeMark a d)‖ := by
  -- BEGIN PROOF
  subst p
  have hm := mark_period_from_root h ht hg hw
  exact ⟨hm.1, hm.2.2⟩
  -- END PROOF

end LeanLibrary.SatelliteWakeMark
