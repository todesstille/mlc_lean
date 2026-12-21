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

theorem all_samples_core {a b : ℝ} {m : ℕ} {r c : ℂ} {x y : ℂ} {U : Set ℂ}
    (h : WakeData a b m r) (hc : c ∈ openWake a b r) (k : MarkedReturn c a b m x y U)
    (ht : c ∈ trapped c (m+1) U) (hn : ∀ j, returnSample m (j+1) c ≠ x) :
    cutCore mandelbrotSet c ⊆ returnLocus a b m r := by
  -- BEGIN PROOF
  rw [returnLocus]
  exact subset_iInter fun j => core_sample h hc k (ht.2 j) (hn j)
  -- END PROOF

end LeanLibrary.ReturnLocus
