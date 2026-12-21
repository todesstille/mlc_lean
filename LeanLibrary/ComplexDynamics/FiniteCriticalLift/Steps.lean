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

theorem extend_steps {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n d : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) (hd : ValidStep P R (f^[T n] a) d) :
    ∀ i < n+1, ∃ l, extendTime T n d (i+1) = extendTime T n d i + l ∧
      ValidStep P R (f^[extendTime T n d i] a) l := by
  -- BEGIN PROOF
  intro i hi
  by_cases he : i = n
  · subst i
    exact ⟨d, by simp [extendTime], by simpa [extendTime] using hd⟩
  · have hi' : i < n := by omega
    obtain ⟨l, hl, hv⟩ := h.steps i hi'
    have hi₀ : i ≤ n := hi'.le
    have hi₁ : i + 1 ≤ n := hi'
    refine ⟨l, ?_, ?_⟩
    · simpa only [extendTime, if_pos hi₀, if_pos hi₁] using hl
    · simpa only [extendTime, if_pos hi₀] using hv
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
