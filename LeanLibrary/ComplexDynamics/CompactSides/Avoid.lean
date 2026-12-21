module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem image_avoids {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} {V : Set K} {y : X} (hy : y ∈ K)
    (hn : (⟨y,hy⟩ : K) ∉ V) : y ∉ Subtype.val '' V := by
  -- BEGIN PROOF
  rintro ⟨z, hz, he⟩
  exact hn ((Subtype.ext he : z = ⟨y, hy⟩) ▸ hz)
  -- END PROOF

end LeanLibrary.CompactSides
