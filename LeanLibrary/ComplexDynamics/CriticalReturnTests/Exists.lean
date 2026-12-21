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

theorem realized_return {a b : ℝ} {m : ℕ} {r c : ℂ}
    (h : WakeData a b m r) (hc : c ∈ mandelbrotSet) (hw : c ∈ openWake a b r) :
    ∃ x y U, MarkedReturn c a b m x y U := by
  -- BEGIN PROOF
  obtain ⟨x, hg, hr⟩ := gap_in_wake h hc hw
  obtain ⟨U, y, hU⟩ := four_ray_return hg
  exact ⟨x, y, U, hg, hr, hU⟩
  -- END PROOF

end LeanLibrary.CriticalReturnTests
