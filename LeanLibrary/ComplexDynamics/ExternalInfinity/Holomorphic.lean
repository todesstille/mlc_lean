module

public import LeanLibrary.ComplexDynamics.ExternalInfinity.Defs

public section

namespace LeanLibrary.ExternalInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries

theorem analytic_external {c : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) :
    AnalyticOnNhd ℂ (externalPoint g) puncturedBall := by
  -- BEGIN PROOF
  intro z hz
  have hn : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
  exact AnalyticAt.fun_div (h.analytic z hz.1) analyticAt_id hn
  -- END PROOF

end LeanLibrary.ExternalInfinity
