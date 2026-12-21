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

theorem map_room {c : ℂ} {U V : Set ℂ} (hu : Room c U) (hv : Room c V)
    (hi : MapsTo (quadraticMap c) (interior (filled c)) (interior (filled c)))
    (hm : ∃ w ∈ U, quadraticMap c w ∈ V) : MapsTo (quadraticMap c) U V := by
  -- BEGIN PROOF
  have hc := (differentiable_quadraticMap c).continuous
  have hpre := hu.connected.isPreconnected.image (quadraticMap c) hc.continuousOn
  have hsub : quadraticMap c '' U ⊆ interior (filled c) :=
    image_subset_iff.mpr (fun _ hz => hi ((room_interior hu).1 hz))
  obtain ⟨w, hw, hwV⟩ := hm
  exact image_subset_iff.mp
    (room_maximal hv hpre hsub ⟨quadraticMap c w, mem_image_of_mem _ hw, hwV⟩)
  -- END PROOF

end LeanLibrary.InteriorRooms
