module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem pieces_avoid {X : Type*} [TopologicalSpace X] [T2Space X] {K F : Set X} {x : X} (hk : IsCompact K)
    (hf : F.Finite) (hx : x ∈ K)
    (hp : ∀ y ∈ F, ∃ V : Set X, ClosedPiece K V ∧ x ∈ V ∧ y ∉ V)
    (hi : ∀ V W, ClosedPiece K V → ClosedPiece K W → ClosedPiece K (V ∩ W)) :
    ∃ V : Set X, ClosedPiece K V ∧ x ∈ V ∧ Disjoint V F := by
  -- BEGIN PROOF
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    exact ⟨K, ⟨Subset.rfl, hk.isClosed, by simpa only [Set.diff_self] using isClosed_empty⟩,
      hx, disjoint_empty _⟩
  | @insert y F hy _ ih =>
    obtain ⟨V, hV, hxV, hd⟩ := ih (fun z hz => hp z (Set.mem_insert_of_mem _ hz))
    obtain ⟨W, hW, hxW, hyW⟩ := hp y (Set.mem_insert _ _)
    refine ⟨V ∩ W, hi V W hV hW, ⟨hxV, hxW⟩, Set.disjoint_left.mpr ?_⟩
    intro z hz hzf
    rcases Set.mem_insert_iff.mp hzf with rfl | hzf
    · exact hyW hz.2
    · exact Set.disjoint_left.mp hd hz.1 hzf
  -- END PROOF

end LeanLibrary.CompactSides
