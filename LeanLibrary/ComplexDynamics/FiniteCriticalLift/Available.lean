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

theorem next_step {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {U : Set ℂ} {k : ℕ}
    {a x : ℂ} {n : ℕ} {T : ℕ → ℕ} (h : Schedule P R a x n T) (hr : Restricted P k R U)
    (hx : R^[n] x ∈ U \ {0}) : ∃ d, ValidStep P R (f^[T n] a) d := by
  -- BEGIN PROOF
  obtain ⟨hl, he⟩ := h.marks n le_rfl
  apply lift_one hr hl
  · rw [he]
    exact hx.1
  · rw [he]
    simpa only [mem_singleton_iff] using hx.2
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
