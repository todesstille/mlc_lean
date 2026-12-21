module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem radicand_analytic {c : ℂ} {F : ℂ → ℂ} (ha : Approx c F) :
    AnalyticOnNhd ℂ (radicand c F) unitBall ∧ realStart (radicand c F 0) := by
  -- BEGIN PROOF
  refine ⟨?_, by simpa [radicand] using ha.start⟩
  intro z hz
  have hs : AnalyticAt ℂ (fun u : ℂ => u ^ 2) z := analyticAt_id.pow 2
  exact ((ha.analytic _ (disk_square hz)).comp (f := fun u : ℂ => u ^ 2) (x := z) hs).sub
    ((analyticAt_const (v := c)).mul hs)
  -- END PROOF

end LeanLibrary.ExternalApproximants
