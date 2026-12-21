module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Defs

public section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

theorem growth_witness {c : ℂ} (hs : postSeparated c) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ juliaBoundary c, 4 < ‖deriv ((quadraticMap c)^[n]) x‖ := by
  -- BEGIN PROOF
  exact ((eventually_gt_atTop (0 : ℕ)).and (boundary_growth hs)).exists
  -- END PROOF

end LeanLibrary.QuadraticSecants
