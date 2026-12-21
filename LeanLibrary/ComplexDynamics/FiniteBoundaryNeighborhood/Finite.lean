module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Defs

public section

namespace LeanLibrary.FiniteBoundaryNeighborhood

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides

theorem away_from_component {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (x : X) {F : Set X} (hf : F.Finite) :
    (F \ connectedComponentIn K x).Finite ∧
      Disjoint (connectedComponentIn K x) (F \ connectedComponentIn K x) := by
  -- BEGIN PROOF
  exact ⟨hf.sdiff, Set.disjoint_left.mpr fun _ hx hz => hz.2 hx⟩
  -- END PROOF

end LeanLibrary.FiniteBoundaryNeighborhood
