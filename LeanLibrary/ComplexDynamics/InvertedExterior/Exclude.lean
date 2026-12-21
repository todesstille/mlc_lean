module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Defs

public section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

theorem continuum_no_buffer {K B : Set ℂ} (h : FullContinuum K) (ho : IsOpen B)
    (hb : IsOpen (invertRegion B)) (hf : frontier (invertRegion B) ⊆ invertRegion (frontier B))
    (hi : frontier B ⊆ invDomain K) : Disjoint K (invertRegion B) := by
  -- BEGIN PROOF
  have hfront : Disjoint K (frontier (invertRegion B)) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzf
    obtain ⟨hnz, hinv⟩ := hf hzf
    rcases hi hinv with hzero | hout
    · exact inv_ne_zero hnz hzero
    · exact hout (by simpa only [inv_inv] using hz)
  have hcover : K ⊆ invertRegion B ∪ (closure (invertRegion B))ᶜ := by
    intro z hz
    by_cases hzB : z ∈ invertRegion B
    · exact Or.inl hzB
    · exact Or.inr fun hzcl =>
        Set.disjoint_left.mp hfront hz ⟨hzcl, fun hzin => hzB (interior_subset hzin)⟩
  have hzero : (0 : ℂ) ∈ (closure (invertRegion B))ᶜ :=
    (hcover h.zero).resolve_left (fun hz => hz.1 rfl)
  have hout := h.connected.isPreconnected.subset_right_of_subset_union hb
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ hz hc => hc (subset_closure hz)) hcover ⟨0, h.zero, hzero⟩
  exact Set.disjoint_left.mpr fun _ hz hzB => hout hz (subset_closure hzB)
  -- END PROOF

end LeanLibrary.InvertedExterior
