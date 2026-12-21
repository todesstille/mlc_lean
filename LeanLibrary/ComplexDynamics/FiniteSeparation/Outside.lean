module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem outside_compact {X : Type*} [TopologicalSpace X] [T2Space X] {M U : Set X} {x : X} (hm : IsCompact M)
    (hx : x ∈ M) (hu : U ∈ 𝓝[M] x) :
    ∃ F : Set X, IsCompact F ∧ F ⊆ M ∧ x ∉ F ∧ M \ U ⊆ F := by
  -- BEGIN PROOF
  obtain ⟨V, hV, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨O, hOV, ho, hxO⟩ := _root_.mem_nhds_iff.mp hV
  refine ⟨M \ O, hm.diff ho, diff_subset, fun h => h.2 hxO, ?_⟩
  rintro y ⟨hyM, hyU⟩
  exact ⟨hyM, fun hyO => hyU (hs ⟨hOV hyO, hyM⟩)⟩
  -- END PROOF

end LeanLibrary.FiniteSeparation
