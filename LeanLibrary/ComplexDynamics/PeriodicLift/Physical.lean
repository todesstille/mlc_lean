module

public import LeanLibrary.ComplexDynamics.PeriodicLift.Defs

public section

namespace LeanLibrary.PeriodicLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

theorem physical_return_analytic {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a : ℂ} {n t : ℕ}
    (h : Passage P R a n t) : AnalyticAt ℂ (f^[t]) a := by
  -- BEGIN PROOF
  exact segment_analytic (V := V \ {0}) (fun z hz ↦ P.analytic z hz.1) h.path
  -- END PROOF

end LeanLibrary.PeriodicLift
