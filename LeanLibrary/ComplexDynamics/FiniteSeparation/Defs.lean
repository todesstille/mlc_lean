module

public import LeanLibrary.ComplexDynamics.FiniteBoundaryNeighborhood.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

variable {X : Type*} [TopologicalSpace X]

structure FiniteNeighborhood (M : Set X) (x : X) (K : Set X) : Prop where
  subset : K ⊆ M
  compact : IsCompact K
  edge : FiniteEdge M K
  localMem : K ∈ 𝓝[M] x

def FinitelySeparatedAt (M : Set X) (x : X) : Prop :=
  x ∈ M ∧ ∀ y ∈ M, y ≠ x → ∃ K : Set X, FiniteNeighborhood M x K ∧ y ∉ K

end LeanLibrary.FiniteSeparation
