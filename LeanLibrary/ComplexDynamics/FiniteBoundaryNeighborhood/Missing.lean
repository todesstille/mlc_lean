module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem difference_off_edge {X : Type*} [TopologicalSpace X] [T2Space X] {V W F C : Set X}
    (hv : Disjoint V (F \ C)) (hw : C ⊆ W) : Disjoint (V \ W) F := by
  -- BEGIN PROOF
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨hz, hzW⟩ hzF
  exact Set.disjoint_left.mp hv hz ⟨hzF, fun hzC => hzW (hw hzC)⟩
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
