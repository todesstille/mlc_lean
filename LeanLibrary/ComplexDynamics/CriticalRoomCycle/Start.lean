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

theorem union_petal {n : ℕ} [NeZero n] {c a u : ℂ} {ν : ℕ} (C : Chart c a u ν n) (hn : 0 < n) :
    C.petal ⊆ ⋃ i, phases c C.petal n i := by
  -- BEGIN PROOF
  intro z hz
  refine mem_iUnion.mpr ⟨(0 : Fin n), ?_⟩
  simpa only [phases, Fin.val_zero, petalPhase, iterate_zero, image_id] using
    (seed_subset (petal_patch C hn)).2 hz
  -- END PROOF

end LeanLibrary.CriticalRoomCycle
