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

theorem keep_marks {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) (d : ℕ) :
    extendTime T n d 0 = 0 ∧ ∀ i ≤ n, LeftPoint P (f^[extendTime T n d i] a) ∧
      project P (f^[extendTime T n d i] a) = R^[i] x := by
  -- BEGIN PROOF
  refine ⟨?_, ?_⟩
  · simpa only [extendTime, if_pos (Nat.zero_le n)] using h.start
  · intro i hi
    simpa only [extendTime, if_pos hi] using h.marks i hi
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
