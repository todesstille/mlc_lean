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

theorem test_closed_at {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∈ openWake a b r) (he : ¬ TestAt a b m j c)
    (hl : ∀ᶠ d in 𝓝[mandelbrotSet] c,
      d ∈ openWake a b r ∧ (TestAt a b m j d ↔ TestAt a b m j c)) :
    (sampleRegion a b m j r)ᶜ ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  filter_upwards [hl] with d hd
  intro hs
  rcases Set.mem_insert_iff.mp hs with rfl | hs
  · exact LeanLibrary.SatelliteWakeMark.root_not_open h hd.1
  · exact he (hd.2.mp hs.2)
  -- END PROOF

end LeanLibrary.CriticalReturnTests
