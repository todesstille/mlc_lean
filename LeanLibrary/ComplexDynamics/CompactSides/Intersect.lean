module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem piece_inter {X : Type*} [TopologicalSpace X] [T2Space X] {K V W : Set X} (hv : ClosedPiece K V) (hw : ClosedPiece K W) :
    ClosedPiece K (V ∩ W) := by
  -- BEGIN PROOF
  refine ⟨inter_subset_left.trans hv.subset, hv.closed.inter hw.closed, ?_⟩
  rw [Set.sdiff_inter]
  exact hv.rest.union hw.rest
  -- END PROOF

end LeanLibrary.CompactSides
