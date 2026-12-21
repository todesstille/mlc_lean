module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem finite_passage {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {U : Set ℂ}
    (h0 : Passage P R a 0 0)
    (hs : ∀ i t : ℕ, Passage P R a i t → R^[i] x ∈ U \ {0} → ∃ s, Passage P R a (i+1) s)
    {n : ℕ} (hu : ∀ i < n, R^[i] x ∈ U \ {0}) : ∃ t, Passage P R a n t := by
  -- BEGIN PROOF
  induction n with
  | zero => exact ⟨0, h0⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))
    exact hs n t ht (hu n (Nat.lt_succ_self n))
  -- END PROOF

end LeanLibrary.IteratedProjection
