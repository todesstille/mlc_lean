module

public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Defs

public section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem disk_topology :
    SimplyConnectedSpace disk ∧ LocallyPathConnectedSpace disk := by
  -- BEGIN PROOF
  let : ContractibleSpace disk :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have hopen : IsOpen disk := isOpen_ball
  exact ⟨inferInstance, hopen.locallyPathConnectedSpace⟩
  -- END PROOF

end LeanLibrary.HyperbolicComponents
