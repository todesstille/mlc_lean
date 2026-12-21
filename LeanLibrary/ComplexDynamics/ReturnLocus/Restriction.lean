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

theorem restriction_connected {a b : ℝ} {m : ℕ} {c x y : ℂ} {U : Set ℂ}
    (h : MarkedReturn c a b m x y U) :
    IsConnected (trapped c (m+1) U) ↔ c ∈ trapped c (m+1) U := by
  -- BEGIN PROOF
  obtain ⟨V, z, hV⟩ := closed_return_exists h.gap
  have he := single_return_piece h (show MarkedReturn c a b m x z V from
    ⟨h.gap, h.repels, hV.result⟩)
  rw [he]
  exact connected_iff_critical hV
  -- END PROOF

end LeanLibrary.ReturnLocus
