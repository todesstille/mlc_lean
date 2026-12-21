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

theorem extend_path {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n d : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R a x n T) (hd : ValidStep P R (f^[T n] a) d) :
    Segment f (V \ {0}) a (extendTime T n d (n+1)) := by
  -- BEGIN PROOF
  simpa only [extendTime, ite_eq_right (Nat.not_succ_le_self n)] using join_segment h.path hd.path
  -- END PROOF

end LeanLibrary.FiniteCriticalLift
