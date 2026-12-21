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

theorem next_mark {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n d : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) (hd : ValidStep P R (f^[T n] a) d) :
    LeftPoint P (f^[extendTime T n d (n+1)] a) ∧
    project P (f^[extendTime T n d (n+1)] a) = R^[n+1] x := by
  -- BEGIN PROOF
  have hn : ¬ n+1 ≤ n := by omega
  rw [extendTime, if_neg hn, add_comm (T n) d, iterate_add_apply]
  refine ⟨hd.finish, ?_⟩
  rw [hd.projects, (h.marks n le_rfl).2, iterate_succ_apply']
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
