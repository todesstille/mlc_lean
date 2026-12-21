module

public import LeanLibrary.ComplexDynamics.PetalProjection.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnStep

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection

variable {f : ℂ → ℂ} {V : Set ℂ}

structure Crossing (P : PetalData f V) (k : ℕ) (y : ℂ) : Prop where
  start : y ∈ P.region
  right : 1/2 < (P.coord y).re
  path : Segment f V y k
  finish : LeftPoint P (f^[k] y)

structure Restricted (P : PetalData f V) (k : ℕ) (R : ℂ → ℂ) (U : Set ℂ) : Prop where
  positive : 0 < k
  represents : ∀ x ∈ U, x ≠ 0 → ∃ y : ℂ, Crossing P k y ∧
    project P y = x ∧ project P (f^[k] y) = R x

structure ValidStep (P : PetalData f V) (R : ℂ → ℂ) (a : ℂ) (n : ℕ) : Prop where
  positive : 0 < n
  time : P.width - 3/2 ≤ n
  path : Segment f (V \ {0}) a n
  finish : LeftPoint P (f^[n] a)
  projects : project P (f^[n] a) = R (project P a)

end LeanLibrary.ReturnStep
