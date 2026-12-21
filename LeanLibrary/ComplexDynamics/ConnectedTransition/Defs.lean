module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Result
public import Mathlib.Topology.Perfect

@[expose] public section
noncomputable section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

variable {f : ℂ → ℂ} {V : Set ℂ}

structure ConnectedPiece (P : PetalData f V) (k : ℕ) (S : Set ℂ) : Prop where
  positive : 0 < k
  connected : IsPreconnected S
  nontrivial : S.Nontrivial
  crosses : ∀ y ∈ S, Crossing P k y

structure Projected (P : PetalData f V) (k : ℕ) (S : Set ℂ) (R : ℂ → ℂ) (U : Set ℂ) : Prop where
  openDomain : IsOpen U
  analytic : AnalyticOnNhd ℂ R U
  subset : U ⊆ insert 0 (project P '' S)
  agrees : ∀ z ∈ S, project P z ∈ U → R (project P z) = project P (f^[k] z)

end LeanLibrary.ConnectedTransition
