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

theorem core_in_component {X : Type*} [TopologicalSpace X] [T2Space X] {M K : Set X} {x : X} (hm : IsCompact M)
    (hc : IsPreconnected M) (hx : x ∈ M) (hi : cutCore M x ⊆ K) :
    cutCore M x ⊆ connectedComponentIn K x := by
  -- BEGIN PROOF
  exact (core_connected hm hc hx).isPreconnected.subset_connectedComponentIn (core_self hx) hi
  -- END PROOF

end LeanLibrary.FiniteFrontierTests
