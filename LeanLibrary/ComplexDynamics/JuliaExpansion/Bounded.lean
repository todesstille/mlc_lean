module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem boundary_bounded {c : ℂ} (hc : IsCompact (juliaBoundary c)) :
    ∃ K : ℝ, ∀ x ∈ juliaBoundary c, ‖x‖ ≤ K := by
  -- BEGIN PROOF
  exact isBounded_iff_forall_norm_le.mp hc.isBounded
  -- END PROOF

end LeanLibrary.JuliaExpansion
