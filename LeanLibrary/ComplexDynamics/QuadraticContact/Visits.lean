module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs

public section

namespace LeanLibrary.QuadraticContact

open Complex Function Filter Metric Set
open scoped Topology

theorem visits_invariant {g : ℂ → ℂ} {S : Set ℂ} {m : ℕ}
    (hm : 0 < m) (hs : MapsTo (g^[m]) S S) :
    g ⁻¹' visits g S = visits g S ∧ MapsTo g (visits g S) (visits g S) := by
  -- BEGIN PROOF
  have hforward : MapsTo g (visits g S) (visits g S) := by
    rintro z ⟨n, hn⟩
    cases n with
    | zero =>
      have hz : z ∈ S := hn
      refine ⟨m - 1, ?_⟩
      rw [← Function.iterate_succ_apply]
      change g^[m - 1 + 1] z ∈ S
      rw [Nat.sub_add_cancel hm]
      exact hs hz
    | succ n =>
      refine ⟨n, ?_⟩
      rw [← Function.iterate_succ_apply]
      exact hn
  refine ⟨?_, hforward⟩
  ext z
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hn
  · exact fun hz ↦ hforward hz
  -- END PROOF

end LeanLibrary.QuadraticContact
