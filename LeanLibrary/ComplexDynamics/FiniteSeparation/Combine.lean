module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Defs

public section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

theorem combine_exclusions {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {x : X} {B : Set (Set X)}
    (hb : B.Finite) (h : ∀ K ∈ B, FiniteNeighborhood M x K)
    (h0 : FiniteNeighborhood M x M)
    (hi : ∀ K L, FiniteNeighborhood M x K → FiniteNeighborhood M x L → FiniteNeighborhood M x (K ∩ L)) :
    ∃ V, FiniteNeighborhood M x V ∧ ∀ K ∈ B, V ⊆ K := by
  -- BEGIN PROOF
  induction B, hb using Set.Finite.induction_on with
  | empty => exact ⟨M, h0, fun _ hK => hK.elim⟩
  | @insert K B _ _ ih =>
    obtain ⟨V, hV, hsub⟩ := ih (fun L hL => h L (mem_insert_of_mem _ hL))
    refine ⟨K ∩ V, hi K V (h K (mem_insert _ _)) hV, ?_⟩
    intro L hL
    rcases Set.mem_insert_iff.mp hL with he | hL
    · subst L
      exact inter_subset_left
    · exact inter_subset_right.trans (hsub L hL)
  -- END PROOF

end LeanLibrary.FiniteSeparation
