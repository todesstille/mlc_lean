module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem piece_difference {X : Type*} [TopologicalSpace X] [T2Space X] {K V W : Set X} (hv : ClosedPiece K V) (hw : ClosedPiece K W) :
    ClosedPiece K (V \ W) := by
  -- BEGIN PROOF
  have hd : V \ W = V ∩ (K \ W) := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hv.subset hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
  have hr : K \ (V \ W) = (K \ V) ∪ W := by
    ext z
    constructor
    · intro hz
      by_cases hm : z ∈ V
      · right
        by_contra hn
        exact hz.2 ⟨hm, hn⟩
      · exact Or.inl ⟨hz.1, hm⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, fun h => hz.2 h.1⟩
      · exact ⟨hw.subset hz, fun h => h.2 hz⟩
  exact ⟨fun _ hz => hv.subset hz.1, hd.symm ▸ hv.closed.inter hw.rest,
    hr.symm ▸ hv.rest.union hw.closed⟩
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
