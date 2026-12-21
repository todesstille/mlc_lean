module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem closed_piece_image {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} (hk : IsCompact K)
    {V : Set K} (hv : IsClopen V) : ClosedPiece K (Subtype.val '' V) := by
  -- BEGIN PROOF
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hrange : range (Subtype.val : K → X) = K := by
    ext x
    exact ⟨fun ⟨y, he⟩ => he ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have he : Subtype.val '' Vᶜ = K \ Subtype.val '' V := by
    rw [Set.image_compl_eq_range_sdiff_image Subtype.val_injective, hrange]
  refine ⟨?_, (hv.isClosed.isCompact.image continuous_subtype_val).isClosed, ?_⟩
  · rintro x ⟨y, _, rfl⟩
    exact y.property
  · rw [← he]
    exact (hv.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  -- END PROOF

end LeanLibrary.CompactSides
