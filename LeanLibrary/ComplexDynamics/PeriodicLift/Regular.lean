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

theorem lifted_regular {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n t : ℕ}
    (h : LiftedReturn P R x a n t) (hd : deriv (R^[n]) x ≠ 0) :
    deriv (f^[t]) a ≠ 0 ∧ deriv (project P) a ≠ 0 := by
  -- BEGIN PROOF
  exact ⟨h.multiplier.symm ▸ hd, (project_regular P h.start.1).2⟩
  -- END PROOF

end LeanLibrary.PeriodicLift
