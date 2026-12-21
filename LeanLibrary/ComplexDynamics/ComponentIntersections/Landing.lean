module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem edge_label {p : ℕ} {a c : ℂ} {F : ℂ → ℂ} (h : Extends p a F)
    (hc : c ∈ frontier (region p a)) :
    ∃ l z : ℂ, ‖l‖ = 1 ∧ F l = c ∧ Landing p a c z l ∧ Shape p c z l F := by
  -- BEGIN PROOF
  rw [← h.circle] at hc
  obtain ⟨l, hl, rfl⟩ := hc
  have hn : ‖l‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hl
  obtain ⟨z, hz, _, hshape⟩ := h.boundary l hn
  exact ⟨l, z, hn, rfl, hz, hshape⟩
  -- END PROOF

end LeanLibrary.ComponentIntersections
