module

public import LeanLibrary.ComplexDynamics.ReflectedLift.Defs

public section

namespace LeanLibrary.ReflectedLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.SectorReflection
open scoped ComplexConjugate

theorem schedule_steps {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R criticalValue criticalValue n T) :
    ∀ i < n, T i < T (i+1) ∧ P.width-3/2 ≤ (T (i+1) : ℝ) - T i := by
  -- BEGIN PROOF
  intro i hi
  obtain ⟨d, he, hd⟩ := h.steps i hi
  rw [he, Nat.cast_add]
  have hp := hd.positive
  exact ⟨by omega, by linarith [hd.time]⟩
  -- END PROOF

end LeanLibrary.ReflectedLift
