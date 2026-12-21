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

theorem strict_times {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : T i < T j := by
  -- BEGIN PROOF
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨d, he, hd⟩ := h.steps j (by omega)
    have hlt : T j < T j.succ := by
      rw [he]
      exact Nat.lt_add_of_pos_right hd.positive
    by_cases h' : i < j
    · exact (ih h' (by omega)).trans hlt
    · have hEq : i = j := by omega
      simpa only [hEq] using hlt
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
