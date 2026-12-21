module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem component_in_piece {X : Type*} [TopologicalSpace X] [T2Space X] {K V : Set X} {x : X} (hv : ClosedPiece K V)
    (hx : x ∈ V) : connectedComponentIn K x ⊆ V := by
  -- BEGIN PROOF
  have hs : IsPreconnected (connectedComponentIn K x) := isPreconnected_connectedComponentIn
  have hc : connectedComponentIn K x ⊆ V ∪ (K \ V) := by
    rw [union_comm, Set.sdiff_union_of_subset hv.subset]
    exact connectedComponentIn_subset K x
  have hd : connectedComponentIn K x ∩ (V ∩ (K \ V)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2.2.2 hz.2.1
  apply (isPreconnected_iff_subset_of_disjoint_closed.mp hs _ _ hv.closed hv.rest hc hd).resolve_right
  intro h
  exact (h (mem_connectedComponentIn (hv.subset hx))).2 hx
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
