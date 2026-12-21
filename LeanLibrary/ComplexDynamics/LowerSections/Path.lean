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

theorem full_segment {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {z : ℂ}
    (hd : ∀ i < k, f^[i] z ∈ V) (hl : LeftPoint P (f^[k] z)) :
    Segment f V z k := by
  -- BEGIN PROOF
  intro i hi
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exact hd i hlt
  · exact P.domain hl.1
  -- END PROOF

end LeanLibrary.LowerSections
