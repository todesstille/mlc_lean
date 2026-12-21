module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Defs

public section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem edge_equalities {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {k : ℕ} {y : ℂ} (he : Adjacent P R k y)
    (hacc : ∀ S : Set ℂ, IsOpen S → y ∈ closure S → ∃ᶠ z in 𝓝[≠] y, z ∈ S) :
    ∃ᶠ z in 𝓝[≠] y, R (project P z) = project P (f^[k] z) := by
  -- BEGIN PROOF
  obtain ⟨S, ho, hc, heq⟩ := he
  exact (hacc S ho hc).mono heq
  -- END PROOF

end LeanLibrary.TransitionGerm
