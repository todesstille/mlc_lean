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

theorem test_frontier {X : Type*} [TopologicalSpace X] [T2Space X] {M W : Set X} (ho : IsOpen W)
    (hf : (M ∩ frontier W).Finite) :
    FiniteTest M (M ∩ closure W) (M ∩ frontier W) := by
  -- BEGIN PROOF
  refine ⟨inter_subset_left, hf, ?_, ?_⟩
  · intro z hz hn
    have hw : z ∈ W := by
      by_contra hnW
      apply hn
      refine ⟨hz.1, ?_⟩
      rw [ho.frontier_eq]
      exact ⟨hz.2, hnW⟩
    have hm : M ∈ 𝓝[M] z := self_mem_nhdsWithin
    have hc : closure W ∈ 𝓝[M] z :=
      mem_of_superset (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw)) subset_closure
    exact inter_mem hm hc
  · intro z hz hn
    have hc : z ∈ (closure W)ᶜ := fun hzc => hn ⟨hz, hzc⟩
    exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc))
      (fun _ hw hwK => hw hwK.2)
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
