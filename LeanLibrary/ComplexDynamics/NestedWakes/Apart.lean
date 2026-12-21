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

theorem closures_apart {U V : Set ℂ} {r : ℂ} (hu : IsPreconnected U) (hv : IsOpen V)
    (hr : r ∈ frontier U) (ha : Disjoint (frontier U) (closure V))
    (hb : Disjoint (frontier V) (closure U))
    (hs : ∀ x ∈ closure U, IsPreconnected (closure U) → Disjoint (closure U) (frontier V) →
      x ∉ V → Disjoint (closure U) (closure V)) : Disjoint (closure U) (closure V) := by
  -- BEGIN PROOF
  exact hs r (frontier_subset_closure hr) hu.closure hb.symm
    (fun hrV => Set.disjoint_left.mp ha hr (subset_closure hrV))
  -- END PROOF

end LeanLibrary.NestedWakes
