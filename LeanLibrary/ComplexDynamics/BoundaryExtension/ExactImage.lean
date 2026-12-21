module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem exact_realizes {p : ℕ} {c z l : ℂ} {g y : ℂ → ℂ}
    (h : Parametrizes c z p l g y) :
    ∀ᶠ u in 𝓝 l, u ∈ disk → ∃ w, minimalPeriod (quadraticMap (c + g u)) w = p ∧
      value p (c + g u,w) = u := by
  -- BEGIN PROOF
  exact h.realizes.mono (fun u hu _ ↦ ⟨y u, hu.1, hu.2⟩)
  -- END PROOF

end LeanLibrary.BoundaryExtension
