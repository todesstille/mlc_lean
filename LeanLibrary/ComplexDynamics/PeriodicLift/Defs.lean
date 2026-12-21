module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Result
public import LeanLibrary.ComplexDynamics.FiniteCriticalLift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

variable {f : ℂ → ℂ} {V : Set ℂ}

structure Returns (R : ℂ → ℂ) (U : Set ℂ) (x : ℂ) (n : ℕ) : Prop where
  positive : 0 < n
  orbit : ∀ i < n, R^[i] x ∈ U \ {0}
  closed : R^[n] x = x

structure LiftedReturn (P : PetalData f V) (R : ℂ → ℂ) (x a : ℂ) (n t : ℕ) : Prop where
  start : LeftPoint P a
  projects : project P a = x
  passage : Passage P R a n t
  positive : 0 < t
  closed : f^[t] a = a
  multiplier : deriv (f^[t]) a = deriv (R^[n]) x

end LeanLibrary.PeriodicLift
