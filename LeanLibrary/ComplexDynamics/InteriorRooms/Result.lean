module

public import LeanLibrary.ComplexDynamics.InteriorRooms.Component
public import LeanLibrary.ComplexDynamics.InteriorRooms.Boundary
public import LeanLibrary.ComplexDynamics.InteriorRooms.Include
public import LeanLibrary.ComplexDynamics.InteriorRooms.Bound
public import LeanLibrary.ComplexDynamics.InteriorRooms.Separate
public import LeanLibrary.ComplexDynamics.InteriorRooms.Forward
public import LeanLibrary.ComplexDynamics.InteriorRooms.Continue

public section
noncomputable section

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

variable {c : ℂ} {P Q : Set ℂ}

theorem room_of_patch (h : Patch c P) : Room c (roomOf c P) := by
  obtain ⟨ho,hc,hf⟩ := component_topology isOpen_interior (h.inside (seed_subset h).1)
  exact ⟨ho,hc,fun _ hz => interior_subset (connectedComponentIn_subset _ _ hz),component_bound _ _,
    hf.trans (inside_frontier c)⟩

theorem patch_step (hp : Patch c P) (hq : Patch c Q) (hm : MapsTo (quadraticMap c) P Q) :
    MapsTo (quadraticMap c) (roomOf c P) (roomOf c Q) := by
  obtain ⟨z,hz⟩ := hp.connected.nonempty
  exact map_room (room_of_patch hp) (room_of_patch hq) (interior_forward c)
    ⟨z,(seed_subset hp).2 hz,(seed_subset hq).2 (hm hz)⟩

end LeanLibrary.InteriorRooms
