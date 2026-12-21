module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem passage_projects {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a x : ℂ} {n t : ℕ}
    (h : Passage P R a n t) (hx : project P a = x) :
    project P (f^[t] a) = R^[n] x := by
  -- BEGIN PROOF
  simpa only [hx] using commutes_point h.germ
  -- END PROOF

end LeanLibrary.IteratedProjection
