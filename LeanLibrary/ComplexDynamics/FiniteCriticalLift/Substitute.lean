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

theorem period_time {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) {q C : ℝ} (hw : q-C ≤ P.width) {i : ℕ} (hi : i < n) :
    q - (C+3/2) ≤ (T (i+1) : ℝ) - T i := by
  -- BEGIN PROOF
  obtain ⟨d, he, hd⟩ := h.steps i hi
  rw [he, Nat.cast_add, add_sub_cancel_left]
  exact period_lower hw hd.time
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
