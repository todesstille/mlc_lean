module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Relative
public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Entire
public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Difference
public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Contains
public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Missing
public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Finite

public section
noncomputable section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K M F : Set X} {x : X}

theorem piece_meets_edge (hm : IsPreconnected M) (hi : K ⊆ M)
    (hf : ∀ z ∈ K, z ∉ F → K ∈ 𝓝[M] z)
    {V : Set X} (hv : ClosedPiece K V) (hn : V.Nonempty) (hd : Disjoint V F) : M ⊆ V :=
  closed_whole hm (hv.subset.trans hi) hv.closed hn
    (fun _ hz => piece_neighborhood hv hz (hf _ (hv.subset hz) (Set.disjoint_left.mp hd hz)))

theorem component_piece (hm : IsPreconnected M) (hi : K ⊆ M)
    (hk : IsCompact K) (he : FiniteEdge M K) (hx : x ∈ K) :
    ClosedPiece K (connectedComponentIn K x) := by
  obtain ⟨E,hE,hf⟩ := he
  obtain ⟨hd,hc⟩ := away_from_component K x hE
  obtain ⟨V,hv,hx',ha⟩ := piece_excludes_finite hk hd hx hc
  suffices hh : V = connectedComponentIn K x by rw [← hh]; exact hv
  refine Subset.antisymm ?_ (component_in_piece hv hx')
  intro y hy
  by_contra hn
  obtain ⟨W,hw,hx'',hy'⟩ := piece_excludes hk hx hn
  have hh := piece_meets_edge hm hi hf (piece_difference hv hw)
    ⟨y,hy,hy'⟩ (difference_off_edge ha (component_in_piece hw hx''))
  exact (hh (hi hx)).2 hx''

theorem finite_edge_neighborhood (hm : IsPreconnected M) (hi : K ⊆ M) (hk : IsCompact K)
    (he : FiniteEdge M K) (hx : x ∈ K) (hn : K ∈ 𝓝[M] x) :
    connectedComponentIn K x ∈ 𝓝[M] x :=
  piece_neighborhood (component_piece hm hi hk he hx) (mem_connectedComponentIn hx) hn

end LeanLibrary.FiniteBoundaryNeighborhood
