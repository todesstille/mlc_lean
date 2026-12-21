module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem piece_neighborhood {X : Type*} [TopologicalSpace X] [T2Space X] {K V M : Set X} {x : X} (hv : ClosedPiece K V)
    (hx : x ∈ V) (hk : K ∈ 𝓝[M] x) : V ∈ 𝓝[M] x := by
  -- BEGIN PROOF
  have hx' : x ∈ (K \ V)ᶜ := fun hz => hz.2 hx
  have hrest : (K \ V)ᶜ ∈ 𝓝[M] x :=
    mem_nhdsWithin_of_mem_nhds (hv.rest.isOpen_compl.mem_nhds hx')
  refine mem_of_superset (inter_mem hk hrest) ?_
  intro z hz
  by_contra hn
  exact hz.2 ⟨hz.1, hn⟩
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
