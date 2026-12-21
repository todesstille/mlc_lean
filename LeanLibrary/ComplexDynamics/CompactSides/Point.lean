module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem clopen_separates {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {x y : X}
    (hy : y ∉ connectedComponent x) : ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
  -- BEGIN PROOF
  classical
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter, not_forall] at hy
  obtain ⟨V, hV⟩ := hy
  exact ⟨V.val, V.property.1, V.property.2, hV⟩
  -- END PROOF

end LeanLibrary.CompactSides
