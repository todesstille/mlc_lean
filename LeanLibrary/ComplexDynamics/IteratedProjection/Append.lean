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

theorem append_passage {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a : ℂ} {n t d : ℕ}
    (h : Passage P R a n t) (hd : ValidStep P R (f^[t] a) d)
    (hg : CommutesAt P (R^[n+1]) (t+d) a)
    (ht : n+1 ≤ t+d ∧ (↑(n+1 : ℕ) : ℝ) * (P.width - 3/2) ≤ ((t+d : ℕ) : ℝ)) :
    Passage P R a (n+1) (t+d) := by
  -- BEGIN PROOF
  refine ⟨ht.1, ht.2, join_segment h.path hd.path, ?_, hg⟩
  rw [Nat.add_comm t d, iterate_add_apply]
  exact hd.finish
  -- END PROOF

end LeanLibrary.IteratedProjection
