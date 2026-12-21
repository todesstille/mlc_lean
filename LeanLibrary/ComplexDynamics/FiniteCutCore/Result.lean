module

public import LeanLibrary.ComplexDynamics.FiniteCutCore.Closed
public import LeanLibrary.ComplexDynamics.FiniteCutCore.Self
public import LeanLibrary.ComplexDynamics.FiniteCutCore.Interior
public import LeanLibrary.ComplexDynamics.FiniteCutCore.Cover
public import LeanLibrary.ComplexDynamics.FiniteCutCore.CompactTest
public import LeanLibrary.ComplexDynamics.FiniteCutCore.Singleton

public section
noncomputable section

namespace LeanLibrary.FiniteCutCore

open Function Filter Set Topology
open scoped Topology
open LeanLibrary.CompactSides
open LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.FiniteSeparation

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {x : X}

theorem core_connected (hm : IsCompact M) (hc : IsPreconnected M) (hx : x ∈ M) :
    IsConnected (cutCore M x) := by
  refine ⟨⟨x,core_self hx⟩,connected_core_test (core_compact hm x) ?_⟩
  intro U hu hi
  obtain ⟨B,hb,hk,ha⟩ := core_exclusions hm hu hi
  obtain ⟨K,hK,hl⟩ := combine_exclusions hb hk (finite_whole hm x) (fun _ _ => finite_inter)
  have he := inside_from_exclusion hK.subset (Subset.rfl : M \ U ⊆ M \ U) ha hl
  have hh := component_finite hc hx hK
  exact ⟨_,(component_connected hx hK).2,fun _ hy => hy.2 _ hh,
    fun _ hy => (he (connectedComponentIn_subset _ _ hy)).2⟩

theorem core_connected_at (hm : IsCompact M) (hc : IsPreconnected M) (hx : x ∈ M)
    (hs : cutCore M x ⊆ {x}) : ConnectedAtPoint M x :=
  finite_separation_connected hm hc (core_criterion hx hs)

end LeanLibrary.FiniteCutCore
