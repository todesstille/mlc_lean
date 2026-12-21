module

public import LeanLibrary.ComplexDynamics.AbelContinuation.Defs

public section

namespace LeanLibrary.AbelContinuation

open Complex Function Filter Metric Set Topology Dynamics
open scoped Topology

theorem first_mem {h : ℂ → ℂ} {P : Set ℂ} {z : ℂ} {n : ℕ} (hn : h^[n] z ∈ P) :
    h^[firstHit h P z] z ∈ P ∧ firstHit h P z ≤ n := by
  -- BEGIN PROOF
  let S : Set ℕ := {i | h^[i] z ∈ P}
  have hm : n ∈ S := hn
  change sInf S ∈ S ∧ sInf S ≤ n
  exact ⟨Nat.sInf_mem ⟨n, hm⟩, Nat.sInf_le hm⟩
  -- END PROOF

end LeanLibrary.AbelContinuation
