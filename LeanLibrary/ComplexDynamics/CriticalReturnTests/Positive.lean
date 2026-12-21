module

public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Defs

public section

namespace LeanLibrary.CriticalReturnTests

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests

theorem test_open_at {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (hc : c ∈ openWake a b r) (he : TestAt a b m j c)
    (hl : ∀ᶠ d in 𝓝[mandelbrotSet] c,
      d ∈ openWake a b r ∧ (TestAt a b m j d ↔ TestAt a b m j c)) :
    sampleRegion a b m j r ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  have hm : ∀ᶠ d in 𝓝[mandelbrotSet] c, d ∈ mandelbrotSet := self_mem_nhdsWithin
  filter_upwards [hl, hm] with d hd hdM
  exact Or.inr ⟨⟨hdM, hd.1⟩, hd.2.mpr he⟩
  -- END PROOF

end LeanLibrary.CriticalReturnTests
