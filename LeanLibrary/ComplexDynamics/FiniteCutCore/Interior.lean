module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem component_finite {X : Type*} [TopologicalSpace X] [T2Space X] {M K : Set X} {x : X} (hc : IsPreconnected M)
    (hx : x ∈ M) (h : FiniteNeighborhood M x K) :
    FiniteNeighborhood M x (connectedComponentIn K x) := by
  -- BEGIN PROOF
  have hxK := mem_of_mem_nhdsWithin hx h.localMem
  have hp := component_piece hc h.subset h.compact h.edge hxK
  refine ⟨hp.subset.trans h.subset, h.compact.of_isClosed_subset hp.closed hp.subset, ?_,
    piece_neighborhood hp (mem_connectedComponentIn hxK) h.localMem⟩
  obtain ⟨E, hE, hloc⟩ := h.edge
  exact ⟨E, hE, fun y hy hne => piece_neighborhood hp hy (hloc y (hp.subset hy) hne)⟩
  -- END PROOF

end LeanLibrary.FiniteCutCore
