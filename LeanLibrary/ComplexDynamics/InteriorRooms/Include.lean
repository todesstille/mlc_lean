module

public import LeanLibrary.ComplexDynamics.InteriorRooms.Defs

public section

namespace LeanLibrary.InteriorRooms

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue

theorem seed_subset {c : ℂ} {P : Set ℂ} (h : Patch c P) :
    Classical.epsilon (· ∈ P) ∈ P ∧ P ⊆ roomOf c P := by
  -- BEGIN PROOF
  have hs : Classical.epsilon (· ∈ P) ∈ P := Classical.epsilon_spec h.connected.nonempty
  exact ⟨hs, h.connected.isPreconnected.subset_connectedComponentIn hs h.inside⟩
  -- END PROOF

end LeanLibrary.InteriorRooms
