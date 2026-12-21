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

theorem passage_continuous {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a : ℂ} {n t : ℕ} (h : Passage P R a n t) :
    ContinuousAt (f^[t]) a := by
  -- BEGIN PROOF
  have ha : AnalyticOnNhd ℂ f (V \ {0}) := fun z hz => P.analytic z hz.1
  exact (segment_analytic ha h.path).continuousAt
  -- END PROOF

end LeanLibrary.IteratedProjection
