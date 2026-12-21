module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Defs

public section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

theorem ordered_labels {p q d : ℕ} {l m u : ℂ} (hd : 0 < d) (hlt : p < q)
    (h : Label p d l u) (k : Label q d m u) :
    p = d ∧ l = u ∧ m = 1 ∧ ∃ r : ℕ, 1 < r ∧ q = p*r ∧ IsPrimitiveRoot l r := by
  -- BEGIN PROOF
  rcases h with ⟨rfl, rfl⟩ | ⟨_, r, hr, hpr, hroot⟩
  · rcases k with ⟨rfl, _⟩ | ⟨hm, s, hs, hq, hprim⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨rfl, rfl, hm, s, hs, hq, hprim⟩
  · rcases k with ⟨hqd, _⟩ | ⟨_, s, _, hq, hprim⟩
    · have hdp : d < p := by
        simpa only [Nat.mul_one, ← hpr] using Nat.mul_lt_mul_of_pos_left hr hd
      rw [hqd] at hlt
      exact (not_lt_of_ge hdp.le hlt).elim
    · rw [hpr, hq, hroot.unique hprim] at hlt
      exact (lt_irrefl _ hlt).elim
  -- END PROOF

end LeanLibrary.ComponentIntersections
