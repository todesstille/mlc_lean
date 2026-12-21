module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem core_compact {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} (hm : IsCompact M) (x : X) :
    IsCompact (cutCore M x) := by
  -- BEGIN PROOF
  have he : cutCore M x = M ∩ (⋂ K : {K : Set X // FiniteNeighborhood M x K}, K.val) := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1, mem_iInter.mpr (fun K => hy.2 K.val K.property)⟩
    · intro hy
      exact ⟨hy.1, fun K hK => mem_iInter.mp hy.2 ⟨K, hK⟩⟩
  rw [he]
  exact hm.inter_right (isClosed_iInter (fun K => K.property.compact.isClosed))
  -- END PROOF

end LeanLibrary.FiniteCutCore
