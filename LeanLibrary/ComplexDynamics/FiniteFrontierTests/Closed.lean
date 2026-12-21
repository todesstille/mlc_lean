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

theorem test_compact {X : Type*} [TopologicalSpace X] [T2Space X] {M K E : Set X} (hm : IsCompact M)
    (ht : FiniteTest M K E) : IsCompact K := by
  -- BEGIN PROOF
  refine hm.of_isClosed_subset (isClosed_of_closure_subset ?_) ht.subset
  intro z hz
  have hzM := closure_minimal ht.subset hm.isClosed hz
  by_contra hn
  have hcompl : Kᶜ ∈ 𝓝[K] z := nhdsWithin_mono z ht.subset (ht.fails z hzM hn)
  have he := inter_mem (self_mem_nhdsWithin : K ∈ 𝓝[K] z) hcompl
  rw [inter_compl_self] at he
  exact (mem_closure_iff_nhdsWithin_neBot.mp hz).ne (empty_mem_iff_bot.mp he)
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
