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

theorem continue_piece {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {k : ℕ} {y : ℂ} (hc : Crossing P k y)
    (hr : AnalyticAt ℂ R (project P y))
    (hf : ∃ᶠ z in 𝓝[≠] y, R (project P z) = project P (f^[k] z)) :
    CommutesAt P R k y := by
  -- BEGIN PROOF
  exact germ_identity
    (hr.comp (project_regular P hc.start).1)
    ((project_regular P hc.finish.1).1.comp (segment_analytic P.analytic hc.path))
    hf
  -- END PROOF

end LeanLibrary.ConnectedTransition
