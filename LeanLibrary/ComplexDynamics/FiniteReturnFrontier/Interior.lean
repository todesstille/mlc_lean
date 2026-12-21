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

theorem interior_sample {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (ht : TestAt a b m j c) (hn : c ∉ collisionSet m j) : sampleRegion a b m j r ∈ 𝓝[mandelbrotSet] c := by
  -- BEGIN PROOF
  obtain ⟨x, y, U, hk, hi⟩ := ht
  exact sample_neighborhood h hc hk hi (fun hf => hn (sample_on_frontier hk hf).2)
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
