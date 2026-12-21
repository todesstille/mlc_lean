module

public import LeanLibrary.ComplexDynamics.InteriorRooms.Defs

public section

namespace LeanLibrary.InteriorRooms

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue

theorem component_topology {O : Set ℂ} {b : ℂ} (ho : IsOpen O) (hb : b ∈ O) :
    IsOpen (connectedComponentIn O b) ∧ IsConnected (connectedComponentIn O b) ∧
    frontier (connectedComponentIn O b) ⊆ frontier O := by
  -- BEGIN PROOF
  have hc : IsOpen (connectedComponentIn O b) := ho.connectedComponentIn
  refine ⟨hc, isConnected_connectedComponentIn_iff.mpr hb, ?_⟩
  rw [ho.frontier_eq, hc.frontier_eq]
  intro z hz
  refine ⟨closure_mono (connectedComponentIn_subset O b) hz.1, ?_⟩
  intro hzO
  obtain ⟨V, ⟨hVo, hzV, hVc⟩, hVO⟩ :=
    (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp (ho.mem_nhds hzO)
  obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hz.1 V hVo hzV
  have hVC : V ⊆ connectedComponentIn O b := by
    rw [connectedComponentIn_eq hwC]
    exact hVc.isPreconnected.subset_connectedComponentIn hwV hVO
  exact hz.2 (hVC hzV)
  -- END PROOF

end LeanLibrary.InteriorRooms
