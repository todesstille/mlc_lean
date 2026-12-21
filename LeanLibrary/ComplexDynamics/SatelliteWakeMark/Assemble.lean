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

theorem branch_of_extension {a b : ℝ} {r x : ℂ} {p : ℕ} {f : ℂ → ℂ}
    (hp : minimalPeriod (quadraticMap r) x = p) (hd : deriv ((quadraticMap r)^[p]) x ≠ 1)
    (hx : f r = x) (he : EqOn f (wakeMark a) (openWake a b r))
    (hf : AnalyticOnNhd ℂ f (insert r (openWake a b r)))
    (hw : ∀ d ∈ openWake a b r, minimalPeriod (quadraticMap d) (wakeMark a d) = p ∧
      1 < ‖deriv ((quadraticMap d)^[p]) (wakeMark a d)‖) : WakeBranch a b r x p f := by
  -- BEGIN PROOF
  have hW (d : ℂ) (hm : d ∈ openWake a b r) :
      minimalPeriod (quadraticMap d) (f d) = p ∧
        1 < ‖deriv ((quadraticMap d)^[p]) (f d)‖ := by
    rw [he hm]
    exact hw d hm
  refine ⟨hx, he, hf, ?_, ?_, fun d hm => (hW d hm).2,
    fun d hm => branch_multiplier (hf d hm) p⟩
  · rintro d (rfl | hm)
    · rw [hx]
      exact hp
    · exact (hW d hm).1
  · rintro d (rfl | hm)
    · rw [hx]
      exact hd
    · exact repelling_ne_one (hW d hm).2
  -- END PROOF

end LeanLibrary.SatelliteWakeMark
