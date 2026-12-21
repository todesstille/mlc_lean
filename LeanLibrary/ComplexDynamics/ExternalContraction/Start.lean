module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem neighbor_zero {c : ℂ} {F : ℕ → ℂ → ℂ} (hc : RootChain c F)
    {z : ℂ} (hz : z ∈ unitBall) : ‖F 1 z - F 0 z‖ ≤ neighborBound 0 := by
  -- BEGIN PROOF
  calc
    ‖F 1 z - F 0 z‖ ≤ ‖F 1 z‖ + ‖F 0 z‖ := norm_sub_le _ _
    _ ≤ 4 + 4 := add_le_add ((hc.valid 1).bounded z hz) ((hc.valid 0).bounded z hz)
    _ = neighborBound 0 := by norm_num [neighborBound]
  -- END PROOF

end LeanLibrary.ExternalContraction
