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

theorem return_locus_compact {a b : ℝ} {m : ℕ} {r : ℂ}
    (h : WakeData a b m r) :
    IsCompact (returnLocus a b m r) ∧ returnLocus a b m r ⊆ closedWake a b r ∧
      r ∈ returnLocus a b m r := by
  -- BEGIN PROOF
  have hs : returnLocus a b m r ⊆ closedWake a b r :=
    fun _ hz => sample_body h (Set.mem_iInter.mp hz 0)
  have hc : IsClosed (returnLocus a b m r) :=
    isClosed_iInter fun j => (sample_compact h j).isClosed
  exact ⟨(closed_wake_continuum h).1.of_isClosed_subset hc hs, hs,
    Set.mem_iInter.mpr fun _ => Set.mem_insert _ _⟩
  -- END PROOF

end LeanLibrary.ReturnLocus
