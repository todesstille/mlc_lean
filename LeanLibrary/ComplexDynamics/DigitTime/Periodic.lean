module

public import LeanLibrary.ComplexDynamics.DigitTime.Defs

public section

namespace LeanLibrary.DigitTime

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition
open LeanLibrary.DigitChart LeanLibrary.SectorReflection LeanLibrary.ReflectedLift
open scoped ComplexConjugate

theorem periodic_clock {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {x a : ℂ} {n t : ℕ} {m r K : ℝ}
    (h : LiftedReturn P R x a n t) (hw : |m| - clockLoss r K ≤ P.width - 3/2) :
    n * (|m| - clockLoss r K) ≤ (t : ℝ) := by
  -- BEGIN PROOF
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)).trans h.passage.time
  -- END PROOF

end LeanLibrary.DigitTime
