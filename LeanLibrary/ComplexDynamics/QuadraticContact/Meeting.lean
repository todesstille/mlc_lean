module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem common_visit {g : ℂ → ℂ} {S T : Set ℂ} {m k l : ℕ}
    (hS : MapsTo (g^[m]) S S) (hT : MapsTo (g^[m]) T T)
    (hk : g^[k] 0 ∈ S) (hl : g^[l] 0 ∈ T) (he : k % m = l % m) :
    ∃ z, z ∈ S ∧ z ∈ T := by
  -- BEGIN PROOF
  have htime : m * (l / m) + k = m * (k / m) + l := by
    have hk' := Nat.mod_add_div k m
    have hl' := Nat.mod_add_div l m
    omega
  refine ⟨g^[m * (l / m) + k] 0, ?_, ?_⟩
  · rw [iterate_add_apply, iterate_mul]
    exact hS.iterate (l / m) hk
  · rw [htime, iterate_add_apply, iterate_mul]
    exact hT.iterate (k / m) hl
  -- END PROOF

end LeanLibrary.QuadraticContact
