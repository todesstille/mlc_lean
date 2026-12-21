module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem core_exclusions {X : Type*} [TopologicalSpace X] [T2Space X] {M U : Set X} {x : X} (hm : IsCompact M)
    (hu : IsOpen U) (hi : cutCore M x ⊆ U) :
    ∃ B : Set (Set X), B.Finite ∧ (∀ K ∈ B, FiniteNeighborhood M x K) ∧
      ∀ y ∈ M \ U, ∃ K ∈ B, y ∉ K := by
  -- BEGIN PROOF
  apply compact_exclusions (hm.diff hu)
  rintro y ⟨hyM, hyU⟩
  have he : ∃ K : Set X, FiniteNeighborhood M x K ∧ y ∉ K := by
    by_contra! h
    exact hyU (hi ⟨hyM, h⟩)
  obtain ⟨K, hK, hn⟩ := he
  exact ⟨K, hK, hK.compact.isClosed, hn⟩
  -- END PROOF

end LeanLibrary.FiniteCutCore
