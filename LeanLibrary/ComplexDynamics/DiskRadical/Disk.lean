module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem disk_simply_connected : IsSimplyConnected unitBall := by
  -- BEGIN PROOF
  letI : ContractibleSpace unitBall :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  change SimplyConnectedSpace unitBall
  infer_instance
  -- END PROOF

end LeanLibrary.DiskRadical
