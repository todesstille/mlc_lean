module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem finite_whole {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} (hm : IsCompact M) (x : X) :
    FiniteNeighborhood M x M := by
  -- BEGIN PROOF
  exact ⟨subset_rfl, hm, ⟨∅, finite_empty, fun _ _ _ => self_mem_nhdsWithin⟩,
    self_mem_nhdsWithin⟩
  -- END PROOF

end LeanLibrary.FiniteSeparation
