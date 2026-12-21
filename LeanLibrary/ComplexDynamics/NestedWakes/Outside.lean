module

public import LeanLibrary.ComplexDynamics.NestedWakes.Defs

public section

namespace LeanLibrary.NestedWakes

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.ClosedParameters
open LeanLibrary.TraceSeparator LeanLibrary.DynamicalRays LeanLibrary.WakeBoundary LeanLibrary.TwoWakeSides
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.LocalWake LeanLibrary.SatelliteWakeMark
open LeanLibrary.WakeSeparation

theorem zero_exterior {a b : ℝ} {m : ℕ} {r : ℂ} (h : WakeData a b m r) :
    (0:ℂ) ∉ openWake a b r := by
  -- BEGIN PROOF
  change (0 : ℂ) ∈ (openWake a b r)ᶜ
  rw [(outside_formula h).1]
  exact Or.inr (wake_milnor_side h).1
  -- END PROOF

end LeanLibrary.NestedWakes
