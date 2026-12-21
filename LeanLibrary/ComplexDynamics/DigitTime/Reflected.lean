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

theorem reflected_clock {f R p : ℂ → ℂ} {V : Set ℂ} {n : ℕ} {T : ℕ → ℕ} {W m r K : ℝ}
    (h : ReflectedOrbit f R p V W n T) (hw : |m| - clockLoss r K ≤ W - 3/2) :
    ∀ i < n, |m| - clockLoss r K ≤ (T (i+1) : ℝ) - T i := by
  -- BEGIN PROOF
  exact fun i hi ↦ hw.trans (h.time i hi).2
  -- END PROOF

end LeanLibrary.DigitTime
