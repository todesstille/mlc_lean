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

theorem section_union {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) :
    bottomSection P ∪ middleSection P = {z | LeftPoint P z ∧ (P.coord z).im ≤ 2} := by
  -- BEGIN PROOF
  ext z
  simp only [mem_union, bottomSection, middleSection, mem_ofPred_eq]
  constructor
  · rintro (⟨hl, hb⟩ | ⟨hl, _, hm⟩)
    · exact ⟨hl, by linarith⟩
    · exact ⟨hl, hm⟩
  · rintro ⟨hl, hu⟩
    rcases le_total (P.coord z).im (-2) with hb | hm
    · exact Or.inl ⟨hl, hb⟩
    · exact Or.inr ⟨hl, hm, hu⟩
  -- END PROOF

end LeanLibrary.LowerSections
