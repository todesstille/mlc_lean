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

theorem fixed_outside {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {s : ℂ} (hs : f s = s) : s ∉ P.region := by
  -- BEGIN PROOF
  intro hmem
  have he := P.abel s hmem (hs.symm ▸ hmem)
  rw [hs] at he
  have he' : P.coord s + 1 = P.coord s + 0 := he.symm.trans (add_zero _).symm
  exact one_ne_zero (add_left_cancel he')
  -- END PROOF

end LeanLibrary.ConnectedTransition
