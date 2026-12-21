module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem closed_whole {X : Type*} [TopologicalSpace X] [T2Space X] {M V : Set X} (hm : IsPreconnected M) (hi : V ⊆ M)
    (hc : IsClosed V) (hn : V.Nonempty) (ho : ∀ x ∈ V, V ∈ 𝓝[M] x) : M ⊆ V := by
  -- BEGIN PROOF
  haveI : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.mp hm
  let A : Set M := Subtype.val ⁻¹' V
  have ha : IsClopen A := by
    refine ⟨hc.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    exact fun x hx => preimage_coe_mem_nhds_subtype.mpr (ho x hx)
  obtain ⟨x, hx⟩ := hn
  have hA := ha.eq_univ (show A.Nonempty from ⟨⟨x, hi hx⟩, hx⟩)
  intro z hz
  change (⟨z, hz⟩ : M) ∈ A
  rw [hA]
  exact mem_univ _
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
