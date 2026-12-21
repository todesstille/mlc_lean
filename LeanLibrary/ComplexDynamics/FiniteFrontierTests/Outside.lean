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

theorem reverse_test_frontier {X : Type*} [TopologicalSpace X] [T2Space X] {M W : Set X} (ho : IsOpen W)
    (hf : (M ∩ frontier W).Finite) :
    FiniteTest M (M \ W) (M ∩ frontier W) := by
  -- BEGIN PROOF
  refine ⟨diff_subset, hf, ?_, ?_⟩
  · rintro z ⟨hzM, hzW⟩ hzE
    have hz : z ∉ closure W := by
      intro h
      apply hzE
      refine ⟨hzM, ?_⟩
      rw [frontier, ho.interior_eq]
      exact ⟨h, hzW⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hz,
        fun _ h => ⟨h.2, fun hw => h.1 (subset_closure hw)⟩⟩
  · intro z hz h
    have hzW : z ∈ W := Classical.byContradiction (fun hn => h ⟨hz, hn⟩)
    exact mem_of_superset (nhdsWithin_le_nhds (ho.mem_nhds hzW))
      (fun _ hw hw' => hw'.2 hw)
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
