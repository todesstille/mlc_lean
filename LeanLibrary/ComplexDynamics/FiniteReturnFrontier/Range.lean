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

theorem sample_body {a b : ℝ} {m j : ℕ} {r : ℂ}
    (h : WakeData a b m r) : sampleRegion a b m j r ⊆ closedWake a b r := by
  -- BEGIN PROOF
  rw [sampleRegion, wake_formula h]
  exact insert_subset_insert (fun _ hz => hz.1)
  -- END PROOF

end LeanLibrary.FiniteReturnFrontier
