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

theorem inclusion_from_wall {U V : Set ℂ} (hu : IsPreconnected Uᶜ) (hv : IsOpen V)
    (h0 : (0:ℂ) ∉ U) (h1 : (0:ℂ) ∉ V) (hi : frontier V ⊆ U)
    (ha : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (frontier V) →
      (0:ℂ) ∈ S → (0:ℂ) ∉ V → Disjoint S (closure V)) : closure V ⊆ U := by
  -- BEGIN PROOF
  have hd : Disjoint Uᶜ (frontier V) :=
    Set.disjoint_left.mpr fun _ hz hf => hz (hi hf)
  have hc := ha Uᶜ hu hd h0 h1
  intro z hz
  exact not_not.mp fun hzu => Set.disjoint_left.mp hc hzu hz
  -- END PROOF

end LeanLibrary.NestedWakes
