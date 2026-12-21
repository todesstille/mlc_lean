module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Defs

public section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem accumulating_equation {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {S U : Set ℂ} {R : ℂ → ℂ}
    (h : Projected P k S R U) {y : ℂ} (hf : ∃ᶠ z in 𝓝[≠] y, z ∈ S)
    (hu : ∀ᶠ z in 𝓝[≠] y, project P z ∈ U) :
    ∃ᶠ z in 𝓝[≠] y, R (project P z) = project P (f^[k] z) := by
  -- BEGIN PROOF
  exact (hf.and_eventually hu).mono (fun z hz => h.agrees z hz.1 hz.2)
  -- END PROOF

end LeanLibrary.ConnectedTransition
