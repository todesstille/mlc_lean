module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Defs

public section

namespace LeanLibrary.BoundaryBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity

theorem minimal_returns {f : ℂ → ℂ} {p : ℕ} {x : ℂ} (hm : minimalPeriod f x = p) :
    IsPeriodicPt f p x := by
  -- BEGIN PROOF
  rw [← hm]
  exact Function.isPeriodicPt_minimalPeriod f x
  -- END PROOF

end LeanLibrary.BoundaryBranch
