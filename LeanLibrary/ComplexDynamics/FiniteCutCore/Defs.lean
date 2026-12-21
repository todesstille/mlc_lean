module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

variable {X : Type*} [TopologicalSpace X]

def cutCore (M : Set X) (x : X) :=
  {y ∈ M | ∀ K, FiniteNeighborhood M x K → y ∈ K}

end LeanLibrary.FiniteCutCore
