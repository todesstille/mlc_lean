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

theorem return_left {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {B C : Set ℂ} {s z : ℂ}
    (h : LowerData P k B C s) (hz : z ∈ B ∪ C) :
    (∀ i < k, f^[i] z ∈ V) ∧ LeftPoint P (f^[k] z) := by
  -- BEGIN PROOF
  rcases hz with hb | hc
  · have hs := h.backB hb
    exact ⟨hs.1, hs.2.1⟩
  · have hs := h.backC hc
    exact ⟨hs.1, hs.2.1⟩
  -- END PROOF

end LeanLibrary.LowerSections
