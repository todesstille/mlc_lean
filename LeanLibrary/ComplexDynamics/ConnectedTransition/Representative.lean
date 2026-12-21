module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Defs

public section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem nonzero_rep {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {S U : Set ℂ} {R : ℂ → ℂ}
    (h : Projected P k S R U) {x : ℂ} (hu : x ∈ U) (hn : x ≠ 0) :
    ∃ y ∈ S, project P y = x := by
  -- BEGIN PROOF
  exact (mem_insert_iff.mp (h.subset hu)).resolve_left hn
  -- END PROOF

end LeanLibrary.ConnectedTransition
