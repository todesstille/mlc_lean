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

theorem direct_clock {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {n : ℕ} {T : ℕ → ℕ} {m r K : ℝ}
    (h : Schedule P R criticalValue criticalValue n T)
    (hw : |m| - clockLoss r K ≤ P.width - 3/2) :
    ∀ i < n, |m| - clockLoss r K ≤ (T (i+1) : ℝ) - T i := by
  -- BEGIN PROOF
  exact fun i hi => hw.trans (schedule_steps h i hi).2
  -- END PROOF

end LeanLibrary.DigitTime
