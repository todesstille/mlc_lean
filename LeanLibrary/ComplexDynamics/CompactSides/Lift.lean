module

public import LeanLibrary.ComplexDynamics.CompactSides.Defs

public section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

theorem outside_component {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} {x y : X} (hx : x ∈ K) (hy : y ∈ K)
    (hn : y ∉ connectedComponentIn K x) :
    (⟨y,hy⟩ : K) ∉ connectedComponent (⟨x,hx⟩ : K) := by
  -- BEGIN PROOF
  intro h
  apply hn
  rw [connectedComponentIn_eq_image hx]
  exact ⟨⟨y, hy⟩, h, rfl⟩
  -- END PROOF

end LeanLibrary.CompactSides
