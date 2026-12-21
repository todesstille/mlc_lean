module

public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Exists
public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Unique
public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Local
public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Member
public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Positive
public import LeanLibrary.ComplexDynamics.CriticalReturnTests.Negative

public section
noncomputable section

namespace LeanLibrary.CriticalReturnTests

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests

variable {a b : ℝ} {m j : ℕ} {r c x y : ℂ} {U : Set ℂ}

theorem sample_stable (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (hk : MarkedReturn c a b m x y U) (hn : returnSample m j c ∉ frontier U) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c,
      d ∈ openWake a b r ∧ (TestAt a b m j d ↔ TestAt a b m j c) :=
  test_nearby h hc hk hn (fun _ hd => realized_return h hd)
    (fun _ _ _ _ hv => test_by_piece hv)

theorem sample_neighborhood (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (hk : MarkedReturn c a b m x y U) (hi : returnSample m j c ∈ closure U)
    (hn : returnSample m j c ∉ frontier U) :
    sampleRegion a b m j r ∈ 𝓝[mandelbrotSet] c :=
  test_open_at hc ((test_by_piece hk).mpr hi) (sample_stable h hc hk hn)

theorem sample_exterior (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (hk : MarkedReturn c a b m x y U) (hi : returnSample m j c ∉ closure U) :
    (sampleRegion a b m j r)ᶜ ∈ 𝓝[mandelbrotSet] c :=
  test_closed_at h hc (fun he => hi ((test_by_piece hk).mp he))
    (sample_stable h hc hk (fun he => hi he.1))

end LeanLibrary.CriticalReturnTests
