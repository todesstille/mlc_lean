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

theorem region_union {ι : Type} {c : ℂ} {U : ι → Set ℂ} {σ : ι → ι} (h : RoomFamily c U)
    (hf : ∀ i, MapsTo (quadraticMap c) (U i) (U (σ i))) :
    WholeRegion c (⋃ i, U i) := by
  -- BEGIN PROOF
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (room_interior (h.room i)).1 hi
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨σ i, hf i hi⟩
  · rintro S hc hs ⟨z, hzS, hzU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
    exact (room_maximal (h.room i) hc hs ⟨z, hzS, hi⟩).trans (subset_iUnion U i)
  -- END PROOF

end LeanLibrary.CriticalRoomCycle
