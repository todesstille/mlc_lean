module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem connected_core_test {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} (hc : IsCompact C)
    (hb : ∀ U : Set X, IsOpen U → C ⊆ U → ∃ V, IsConnected V ∧ C ⊆ V ∧ V ⊆ U) :
    IsPreconnected C := by
  -- BEGIN PROOF
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hc.isClosed).mpr
  intro A B hA hB hAB hd
  have hd' : Disjoint (C ∩ A) (C ∩ B) := hd.mono inter_subset_right inter_subset_right
  obtain ⟨U, W, hU, hW, hCU, hCW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hc.inter_right hA) (hc.inter_right hB) hd'
  have hcover : C ⊆ U ∪ W := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · exact Or.inl (hCU ⟨hz, hzA⟩)
    · exact Or.inr (hCW ⟨hz, hzB⟩)
  obtain ⟨V, hV, hCV, hVW⟩ := hb (U ∪ W) (hU.union hW) hcover
  have he : V ∩ (U ∩ W) = ∅ := by rw [hUW.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp hV.isPreconnected U W hU hW hVW he with hVU | hVW'
  · left
    intro z hz
    exact (hAB hz).resolve_right fun hzB => Set.disjoint_left.mp hUW (hVU (hCV hz)) (hCW ⟨hz, hzB⟩)
  · right
    intro z hz
    exact (hAB hz).resolve_left fun hzA => Set.disjoint_left.mp hUW (hCU ⟨hz, hzA⟩) (hVW' (hCV hz))
  -- END PROOF

end LeanLibrary.FiniteCutCore
