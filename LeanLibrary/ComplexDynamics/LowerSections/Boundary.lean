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

theorem external_limit {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {B C : Set ℂ} {s : ℂ}
    (h : LowerData P k B C s) : s ∈ closure (B ∪ C) ∧ s ∉ B ∪ C := by
  -- BEGIN PROOF
  exact ⟨closure_mono subset_union_left h.boundary,
    fun hs => fixed_outside (P := P) h.fixed (h.position s hs).1⟩
  -- END PROOF

end LeanLibrary.LowerSections
