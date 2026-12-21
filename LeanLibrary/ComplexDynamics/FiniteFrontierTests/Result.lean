module

public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Closed
public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Core
public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Open
public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Outside
public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Ball
public import LeanLibrary.ComplexDynamics.FiniteFrontierTests.Component

public section
noncomputable section

namespace LeanLibrary.FiniteFrontierTests

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation
open LeanLibrary.FiniteCutCore

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M K E : Set X} {x : X}

theorem core_passes (hm : IsCompact M) (ht : FiniteTest M K E)
    (hx : x ∈ K) (hn : x ∉ E) : cutCore M x ⊆ K := by
  have hh : FiniteNeighborhood M x K :=
    ⟨ht.subset,test_compact hm ht,⟨E,ht.finite,ht.holds⟩,ht.holds x hx hn⟩
  exact fun _ hy => hy.2 K hh

theorem finite_frontier_connected (hm : IsCompact M) (hc : IsPreconnected M) (hx : x ∈ M)
    (hs : ∀ y ∈ M, y ≠ x → ∃ W : Set X, IsOpen W ∧ (M ∩ frontier W).Finite ∧
      x ∈ W ∧ y ∉ closure W) : ConnectedAtPoint M x := by
  apply core_connected_at hm hc hx
  intro y hy
  by_contra hn
  obtain ⟨W,ho,hf,hi,ha⟩ := hs y hy.1 (fun h => hn (Set.mem_singleton_iff.mpr h))
  obtain ⟨hl,hr,he⟩ := cut_ball ho hx hi ha
  exact he (core_passes hm (test_frontier ho hf) hl hr hy)

end LeanLibrary.FiniteFrontierTests
