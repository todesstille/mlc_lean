module

public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Defs

public section

namespace LeanLibrary.FiniteFrontierTests

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation
open LeanLibrary.FiniteCutCore

theorem cut_ball {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {x y : X} {W : Set X} (ho : IsOpen W)
    (hx : x ∈ M) (hi : x ∈ W) (hy : y ∉ closure W) :
    x ∈ M ∩ closure W ∧ x ∉ M ∩ frontier W ∧ y ∉ M ∩ closure W := by
  -- BEGIN PROOF
  rw [ho.frontier_eq]
  exact ⟨⟨hx, subset_closure hi⟩, fun h => h.2.2 hi, fun h => hy h.2⟩
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
