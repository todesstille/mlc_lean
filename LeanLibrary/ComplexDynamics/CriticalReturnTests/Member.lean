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

theorem inside_sample {a b : ℝ} {m j : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∈ mandelbrotSet) (hw : c ∈ openWake a b r) :
    c ∈ sampleRegion a b m j r ↔ TestAt a b m j c := by
  -- BEGIN PROOF
  have hn : c ≠ r := fun he => root_not_open h (he ▸ hw)
  unfold sampleRegion
  rw [Set.mem_insert_iff, or_iff_right hn]
  exact ⟨fun ht => ht.2, fun ht => ⟨⟨hc, hw⟩, ht⟩⟩
  -- END PROOF

end LeanLibrary.CriticalReturnTests
