module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem count_phases {U : Finset ℂ} {q : ℕ} (hq : 0 < q)
    (color : ℂ → ℕ) (h : ∀ u ∈ U, ∀ v ∈ U, color u % q = color v % q → u = v) :
    U.card ≤ q := by
  -- BEGIN PROOF
  rw [← Finset.card_range q]
  refine Finset.card_le_card_of_injOn (fun u ↦ color u % q) ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  · intro u hu v hv he
    exact h u hu v hv he
  -- END PROOF

end LeanLibrary.QuadraticContact
