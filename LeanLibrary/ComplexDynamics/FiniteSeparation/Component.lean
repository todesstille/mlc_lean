module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem component_connected {X : Type*} [TopologicalSpace X] [T2Space X] {M K : Set X} {x : X} (hx : x ∈ M)
    (hk : FiniteNeighborhood M x K) :
    x ∈ K ∧ IsConnected (connectedComponentIn K x) := by
  -- BEGIN PROOF
  have hxK := mem_of_mem_nhdsWithin hx hk.localMem
  exact ⟨hxK, ⟨⟨x, mem_connectedComponentIn hxK⟩, isPreconnected_connectedComponentIn⟩⟩
  -- END PROOF

end LeanLibrary.FiniteSeparation
