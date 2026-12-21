module

public import LeanLibrary.ComplexDynamics.WakeSeparation.Defs

public section

namespace LeanLibrary.WakeSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark

theorem common_tip_connected {a b : ℝ} {r : ℂ}
    (ha : IsPreconnected (closedTrace (direction a) r))
    (hb : IsPreconnected (closedTrace (direction b) r)) :
    IsPreconnected (wakeBoundary a b r) ∧ r ∈ wakeBoundary a b r := by
  -- BEGIN PROOF
  have hr₁ : r ∈ closedTrace (direction a) r := Set.mem_insert _ _
  have hr₂ : r ∈ closedTrace (direction b) r := Set.mem_insert _ _
  exact ⟨IsPreconnected.union r hr₁ hr₂ ha hb, Or.inl hr₁⟩
  -- END PROOF

end LeanLibrary.WakeSeparation
