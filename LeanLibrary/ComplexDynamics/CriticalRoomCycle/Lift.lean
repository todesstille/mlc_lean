module

public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Defs

public section

namespace LeanLibrary.CriticalRoomCycle

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue
open LeanLibrary.InteriorRooms
open LeanLibrary.ClosedReturnMap LeanLibrary.ParabolicRoots LeanLibrary.PeriodicPointAccess
open LeanLibrary.PetalPhases
open LeanLibrary.PrimitiveAccessPair
open LeanLibrary.RoomPhaseRigidity
open LeanLibrary.FiniteRoomTree LeanLibrary.ProjectionOrbit
open LeanLibrary.PhaseIndex

theorem critical_preimage {c : ℂ} {U V : Set ℂ} (hu : Room c U) (hv : Room c V) (hc : c ∈ V)
    (hm : MapsTo (quadraticMap c) U V) : (0:ℂ) ∈ U := by
  -- BEGIN PROOF
  have hp := connected_quadratic_preimage hv.connected.isPreconnected hc
  have hi : (quadraticMap c) ⁻¹' V ⊆ interior (filled c) :=
    (preimage_mono (room_interior hv).1).trans (interior_pull c)
  obtain ⟨z, hz⟩ := hu.connected.nonempty
  have hsub := room_maximal hu hp.isPreconnected hi ⟨z, hm hz, hz⟩
  apply hsub
  change quadraticMap c 0 ∈ V
  simpa only [quadraticMap_def, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using hc
  -- END PROOF

end LeanLibrary.CriticalRoomCycle
