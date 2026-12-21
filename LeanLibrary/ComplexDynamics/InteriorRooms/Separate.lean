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

theorem room_separate {c : ℂ} {U V : Set ℂ} (hu : Room c U) (hv : Room c V) (hne : U ≠ V) :
    Disjoint U V := by
  -- BEGIN PROOF
  apply Set.disjoint_left.mpr
  intro z hzU hzV
  apply hne
  exact Subset.antisymm
    (room_maximal hv hu.connected.isPreconnected (room_interior hu).1 ⟨z, hzU, hzV⟩)
    (room_maximal hu hv.connected.isPreconnected (room_interior hv).1 ⟨z, hzV, hzU⟩)
  -- END PROOF

end LeanLibrary.InteriorRooms
