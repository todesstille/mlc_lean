module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem inside_from_exclusion {X : Type*} [TopologicalSpace X] [T2Space X] {M U F V : Set X} {B : Set (Set X)}
    (hv : V ⊆ M) (hf : M \ U ⊆ F) (he : ∀ y ∈ F, ∃ K ∈ B, y ∉ K)
    (hi : ∀ K ∈ B, V ⊆ K) : V ⊆ M ∩ U := by
  -- BEGIN PROOF
  intro y hy
  refine ⟨hv hy, ?_⟩
  by_contra hyU
  obtain ⟨K, hK, hn⟩ := he y (hf ⟨hv hy, hyU⟩)
  exact hn (hi K hK hy)
  -- END PROOF

end LeanLibrary.FiniteSeparation
