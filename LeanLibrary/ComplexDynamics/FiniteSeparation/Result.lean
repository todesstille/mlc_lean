module

public import LeanLibrary.ComplexDynamics.FiniteSeparation.Total
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Intersect
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Subcover
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Combine
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Outside
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Inside
public import LeanLibrary.ComplexDynamics.FiniteSeparation.Component

public section
noncomputable section

namespace LeanLibrary.FiniteSeparation

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M U : Set X} {x : X}

theorem finite_basis (hm : IsCompact M) (hx : FinitelySeparatedAt M x)
    (hu : U ∈ 𝓝[M] x) : ∃ K, FiniteNeighborhood M x K ∧ K ⊆ M ∩ U := by
  obtain ⟨F,hf,hi,hn,hs⟩ := outside_compact hm hx.1 hu
  have he : ∀ y ∈ F, ∃ K : Set X, FiniteNeighborhood M x K ∧ IsClosed K ∧ y ∉ K := by
    intro y hy
    obtain ⟨K,hk,ha⟩ := hx.2 y (hi hy) (fun h => hn (h ▸ hy))
    exact ⟨K,hk,hk.compact.isClosed,ha⟩
  obtain ⟨B,hb,hk,ha⟩ := compact_exclusions hf he
  obtain ⟨K,hK,hl⟩ := combine_exclusions hb hk (finite_whole hm x) (fun _ _ => finite_inter)
  exact ⟨K,hK,inside_from_exclusion hK.subset hs ha hl⟩

theorem finite_separation_connected (hm : IsCompact M) (hc : IsPreconnected M)
    (hx : FinitelySeparatedAt M x) : ConnectedAtPoint M x := by
  refine ⟨hx.1,?_⟩
  intro U hu
  obtain ⟨K,hk,hi⟩ := finite_basis hm hx hu
  obtain ⟨ha,hs⟩ := component_connected hx.1 hk
  exact ⟨_,finite_edge_neighborhood hc hk.subset hk.compact hk.edge ha hk.localMem,
    (connectedComponentIn_subset _ _).trans hi,hs⟩

end LeanLibrary.FiniteSeparation
