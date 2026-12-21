module

public import LeanLibrary.ComplexDynamics.LowerSections.Defs

public section

namespace LeanLibrary.LowerSections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition

theorem width_step {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {n : ℕ} {T : ℕ → ℕ}
    (h : Schedule P R criticalValue criticalValue n T) {u : ℂ} {q D K : ℝ}
    (hw : P.width = (u⁻¹).re - K) (hu : q - D ≤ (u⁻¹).re) :
    ∀ i < n, q - (D+K+3/2) ≤ (T (i+1) : ℝ) - T i := by
  -- BEGIN PROOF
  have hb : q - (D+K) ≤ P.width := by rw [hw]; linarith
  exact fun _ hi => period_time h hb hi
  -- END PROOF

end LeanLibrary.LowerSections
