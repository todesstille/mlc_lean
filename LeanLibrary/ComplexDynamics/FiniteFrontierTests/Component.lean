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

theorem intersection_singleton {X : Type*} [TopologicalSpace X] [T2Space X]
    {M : Set X} {K : ℕ → Set X} {x : X}
    (hi : ∀ᶠ i in atTop, cutCore M x ⊆ connectedComponentIn (K i) x)
    (hs : ∀ y, (∀ᶠ i in atTop, y ∈ connectedComponentIn (K i) x) → y = x) :
    cutCore M x ⊆ {x} := by
  -- BEGIN PROOF
  intro y hy
  exact Set.mem_singleton_iff.mpr (hs y (hi.mono fun _ h => h hy))
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
