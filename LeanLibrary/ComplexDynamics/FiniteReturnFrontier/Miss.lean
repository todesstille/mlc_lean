module

public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Defs

public section

namespace LeanLibrary.FiniteReturnFrontier

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays

theorem missing_inside {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∈ closedWake a b r)
    (hn : c ∉ sampleRegion a b m j r) : (sampleRegion a b m j r)ᶜ ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  have hcr : c ≠ r := fun he => hn (Or.inl he)
  rw [wake_formula h, Set.mem_insert_iff, or_iff_right hcr] at hc
  obtain ⟨x, y, U, hk⟩ := realized_return h hc.1 hc.2
  apply sample_exterior h hc.2 hk
  intro hi
  exact hn ((inside_sample h hc.1 hc.2).mpr ((test_by_piece hk).mpr hi))
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
