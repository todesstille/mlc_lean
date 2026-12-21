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

theorem sector_analytic {n m : ℕ} {J : Set ℂ} {θ : ℚ} {r x : ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (h : SectorData n m J θ r x a b f) (S : Set ℂ) (hs : S ⊆ insert r (openWake a b r)) :
    AnalyticOnNhd ℂ f S ∧ AnalyticOnNhd ℂ (fun d => deriv ((quadraticMap d)^[n]) (f d)) S ∧
      ∀ d ∈ S, deriv ((quadraticMap d)^[n]) (f d) ≠ 1 := by
  -- BEGIN PROOF
  exact ⟨h.branch.analytic.mono hs, h.branch.multiplier.mono hs,
    fun d hd => h.branch.simple d (hs hd)⟩
  -- END PROOF

end LeanLibrary.SatelliteSector
