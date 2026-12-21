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

theorem test_nearby {a b : ℝ} {m j : ℕ} {r c : ℂ} {x y : ℂ} {U : Set ℂ}
    (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (hk : MarkedReturn c a b m x y U) (hn : returnSample m j c ∉ frontier U)
    (he : ∀ d ∈ mandelbrotSet, d ∈ openWake a b r → ∃ v w V, MarkedReturn d a b m v w V)
    (hi : ∀ d v w V, MarkedReturn d a b m v w V →
      (TestAt a b m j d ↔ returnSample m j d ∈ closure V)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c,
      d ∈ openWake a b r ∧ (TestAt a b m j d ↔ TestAt a b m j c) := by
  -- BEGIN PROOF
  have hw : openWake a b r ∈ 𝓝[mandelbrotSet] c :=
    nhdsWithin_le_nhds ((wake_open h).mem_nhds hc)
  filter_upwards [hw, eventually_mem_nhdsWithin,
    stable_membership hk (sample_continuous m j).continuousAt hn] with d hd hdM hs
  obtain ⟨v, w, V, hV⟩ := he d hdM hd
  exact ⟨hd, (hi d v w V hV).trans ((hs v w V hV).2.trans (hi c x y U hk).symm)⟩
  -- END PROOF

end LeanLibrary.CriticalReturnTests
