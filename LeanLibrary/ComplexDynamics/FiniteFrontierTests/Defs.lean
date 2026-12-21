module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FiniteFrontierTests

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation
open LeanLibrary.FiniteCutCore

variable {X : Type*} [TopologicalSpace X]

structure FiniteTest (M K E : Set X) : Prop where
  subset : K ⊆ M
  finite : E.Finite
  holds : ∀ z ∈ K, z ∉ E → K ∈ 𝓝[M] z
  fails : ∀ z ∈ M, z ∉ K → Kᶜ ∈ 𝓝[M] z

end LeanLibrary.FiniteFrontierTests
