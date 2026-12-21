module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem core_self {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {x : X} (hx : x ∈ M) : x ∈ cutCore M x := by
  -- BEGIN PROOF
  exact ⟨hx, fun _ hK => (component_connected hx hK).1⟩
  -- END PROOF

end LeanLibrary.FiniteCutCore
