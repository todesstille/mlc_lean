module

public import LeanLibrary.ComplexDynamics.ReturnStep.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteCriticalLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

variable {f : ℂ → ℂ} {V : Set ℂ}

def extendTime (T : ℕ → ℕ) (n d i : ℕ) := if i ≤ n then T i else T n + d

structure Schedule (P : PetalData f V) (R : ℂ → ℂ) (a x : ℂ) (n : ℕ) (T : ℕ → ℕ) : Prop where
  start : T 0 = 0
  marks : ∀ i ≤ n, LeftPoint P (f^[T i] a) ∧ project P (f^[T i] a) = R^[i] x
  steps : ∀ i < n, ∃ d, T (i+1) = T i + d ∧ ValidStep P R (f^[T i] a) d
  path : Segment f (V \ {0}) a (T n)

end LeanLibrary.FiniteCriticalLift
