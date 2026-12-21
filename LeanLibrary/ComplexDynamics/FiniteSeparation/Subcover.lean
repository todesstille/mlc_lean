module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem compact_exclusions {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set X} {P : Set X → Prop} (hf : IsCompact F)
    (he : ∀ y ∈ F, ∃ K : Set X, P K ∧ IsClosed K ∧ y ∉ K) :
    ∃ B : Set (Set X), B.Finite ∧ (∀ K ∈ B, P K) ∧ ∀ y ∈ F, ∃ K ∈ B, y ∉ K := by
  -- BEGIN PROOF
  let A : Set (Set X) := {K | P K ∧ IsClosed K}
  have ho : ∀ K ∈ A, IsOpen Kᶜ := fun _ hK => hK.2.isOpen_compl
  have hc : F ⊆ ⋃ K ∈ A, Kᶜ := by
    intro y hy
    obtain ⟨K, hP, hC, hne⟩ := he y hy
    exact mem_iUnion₂.mpr ⟨K, ⟨hP, hC⟩, hne⟩
  obtain ⟨B, hBA, hB, hcover⟩ := hf.elim_finite_subcover_image ho hc
  refine ⟨B, hB, fun _ hK => (hBA hK).1, ?_⟩
  intro y hy
  obtain ⟨K, hK, hn⟩ := mem_iUnion₂.mp (hcover hy)
  exact ⟨K, hK, hn⟩
  -- END PROOF

end LeanLibrary.FiniteSeparation
