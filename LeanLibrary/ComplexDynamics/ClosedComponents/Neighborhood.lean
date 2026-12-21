module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem open_extension {p : ℕ} {b : ℂ} {F : ℂ → ℂ} (h : Extends p b F) :
    ∃ U : Set ℂ, IsOpen U ∧ closedDisk ⊆ U ∧ AnalyticOnNhd ℂ F U := by
  -- BEGIN PROOF
  exact ⟨{z | AnalyticAt ℂ F z}, isOpen_analyticAt ℂ F, h.analytic, fun _ hz ↦ hz⟩
  -- END PROOF

end LeanLibrary.ClosedComponents
