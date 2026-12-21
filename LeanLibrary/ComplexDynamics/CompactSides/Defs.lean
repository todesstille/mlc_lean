module

public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactSides

open Function Filter Set Topology
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

structure ClosedPiece (K V : Set X) : Prop where
  subset : V ⊆ K
  closed : IsClosed V
  rest : IsClosed (K \ V)

def FiniteEdge (M K : Set X) : Prop :=
  ∃ E : Set X, E.Finite ∧ ∀ x ∈ K, x ∉ E → K ∈ 𝓝[M] x

def ConnectedAtPoint (M : Set X) (x : X) : Prop :=
  x ∈ M ∧ ∀ U ∈ 𝓝[M] x, ∃ V ∈ 𝓝[M] x, V ⊆ M ∩ U ∧ IsConnected V

end LeanLibrary.CompactSides
