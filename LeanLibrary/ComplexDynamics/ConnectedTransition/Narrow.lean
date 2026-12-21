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

theorem restrict_projected {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {k : ℕ} {S U U' : Set ℂ} {R : ℂ → ℂ}
    (h : Projected P k S R U) (ho : IsOpen U') (hs : U' ⊆ U) :
    Projected P k S R U' := by
  -- BEGIN PROOF
  exact ⟨ho, h.analytic.mono hs, hs.trans h.subset, fun z hz hu ↦ h.agrees z hz (hs hu)⟩
  -- END PROOF

end LeanLibrary.ConnectedTransition
