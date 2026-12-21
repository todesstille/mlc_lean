module

public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Defs

public section

namespace LeanLibrary.FiniteCriticalLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

theorem time_lower {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) {j : ℕ} (hj : j ≤ n) :
    j * (P.width - 3/2) ≤ (T j : ℝ) := by
  -- BEGIN PROOF
  induction j with
  | zero => simp [h.start]
  | succ j ih =>
    have hj' : j < n := Nat.lt_of_succ_le hj
    obtain ⟨d, he, hd⟩ := h.steps j hj'
    rw [he]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add (ih hj'.le) hd.time
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
