module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem lifted_avoids {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n t : ℕ}
    (h : LiftedReturn P R x a n t) (j : ℕ) : f^[j] a ∈ V \ {0} := by
  -- BEGIN PROOF
  have hp : IsPeriodicPt f t a := h.closed
  rw [← hp.iterate_mod_apply j]
  exact h.passage.path (j % t) (Nat.mod_lt j h.positive).le
  -- END PROOF

end LeanLibrary.PeriodicLift
