module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem later_hit {h Φ : ℂ → ℂ} {P : Set ℂ} (ha : IsAbelFatouCoordOn h Φ P)
    {z : ℂ} {n m : ℕ} (hn : h^[n] z ∈ P) (hle : n ≤ m) :
    h^[m] z ∈ P ∧ Φ (h^[m] z) - m = Φ (h^[n] z) - n := by
  -- BEGIN PROOF
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = l + n := ⟨m - n, (Nat.sub_add_cancel hle).symm⟩
  rw [Function.iterate_add_apply, Nat.cast_add, ha.iterate_apply hn]
  exact ⟨ha.mapsTo.iterate l hn, by ring⟩
  -- END PROOF

end LeanLibrary.AbelContinuation
