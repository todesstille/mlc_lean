module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem finite_inter {X : Type*} [TopologicalSpace X] [T2Space X] {M K L : Set X} {x : X}
    (hk : FiniteNeighborhood M x K) (hl : FiniteNeighborhood M x L) :
    FiniteNeighborhood M x (K ∩ L) := by
  -- BEGIN PROOF
  obtain ⟨E, hE, hk'⟩ := hk.edge
  obtain ⟨F, hF, hl'⟩ := hl.edge
  refine ⟨inter_subset_left.trans hk.subset, hk.compact.inter hl.compact, ?_,
    inter_mem hk.localMem hl.localMem⟩
  refine ⟨E ∪ F, hE.union hF, ?_⟩
  rintro y ⟨hyK, hyL⟩ hy
  exact inter_mem (hk' y hyK (fun h => hy (Or.inl h)))
    (hl' y hyL (fun h => hy (Or.inr h)))
  -- END PROOF

end LeanLibrary.FiniteSeparation
