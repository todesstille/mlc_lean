module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Defs

public section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

theorem core_criterion {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {x : X} (hx : x ∈ M)
    (h : cutCore M x ⊆ {x}) : FinitelySeparatedAt M x := by
  -- BEGIN PROOF
  refine ⟨hx, ?_⟩
  intro y hy hn
  by_contra! h'
  exact hn (Set.mem_singleton_iff.mp (h ⟨hy, h'⟩))
  -- END PROOF

end LeanLibrary.FiniteCutCore
