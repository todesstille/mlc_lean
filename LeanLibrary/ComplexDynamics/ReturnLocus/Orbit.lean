module

public import LeanLibrary.ComplexDynamics.ReturnLocus.Defs

public section

namespace LeanLibrary.ReturnLocus

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays
open LeanLibrary.FiniteReturnFrontier
open LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity LeanLibrary.ReturnMembership
open LeanLibrary.MandelbrotConnected

theorem orbit_test {a b : ℝ} {m : ℕ} {r c : ℂ} {x y : ℂ} {U : Set ℂ}
    (h : WakeData a b m r) (hc : c ∈ openWake a b r) (k : MarkedReturn c a b m x y U) :
    c ∈ returnLocus a b m r ↔ c ∈ trapped c (m+1) U := by
  -- BEGIN PROOF
  have hm := k.gap.landing.parameter
  rw [returnLocus, mem_iInter, return_criterion hm]
  exact forall_congr' (fun j => (inside_sample (j := j) h hm hc).trans (test_by_piece k))
  -- END PROOF

end LeanLibrary.ReturnLocus
