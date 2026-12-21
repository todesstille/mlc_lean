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

theorem test_by_piece {a b : ℝ} {m j : ℕ} {c x y : ℂ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) :
    TestAt a b m j c ↔ returnSample m j c ∈ closure U := by
  -- BEGIN PROOF
  constructor
  · rintro ⟨v, w, V, hV, ht⟩
    rwa [single_return_piece hV h] at ht
  · exact fun ht => ⟨x, y, U, h, ht⟩
  -- END PROOF

end LeanLibrary.CriticalReturnTests
