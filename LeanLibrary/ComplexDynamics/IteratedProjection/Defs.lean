module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

variable {f : ℂ → ℂ} {V : Set ℂ}

structure Passage (P : PetalData f V) (R : ℂ → ℂ) (a : ℂ) (n t : ℕ) : Prop where
  count : n ≤ t
  time : n * (P.width - 3/2) ≤ (t : ℝ)
  path : Segment f (V \ {0}) a t
  finish : LeftPoint P (f^[t] a)
  germ : CommutesAt P (R^[n]) t a

end LeanLibrary.IteratedProjection
