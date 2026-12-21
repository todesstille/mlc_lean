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

theorem lifted_time {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n t : ℕ}
    (h : LiftedReturn P R x a n t) {q C : ℝ} (hw : q-C ≤ P.width) :
    n * (q - (C+3/2)) ≤ (t : ℝ) := by
  -- BEGIN PROOF
  have hb : q - (C+3/2) ≤ P.width - 3/2 := by linarith
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans h.passage.time
  -- END PROOF

end LeanLibrary.PeriodicLift
