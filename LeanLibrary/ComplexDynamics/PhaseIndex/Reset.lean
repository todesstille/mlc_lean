module

public import LeanLibrary.ComplexDynamics.PhaseIndex.Defs

public section

namespace LeanLibrary.PhaseIndex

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
open Fin.NatCast

theorem index_reset {n : ℕ} [NeZero n] (i : Fin n) (he : nextIndex^[n] i = i + (n : Fin n)) :
    nextIndex^[n] i = i := by
  -- BEGIN PROOF
  have hn : (n : Fin n) = 0 := by
    apply Fin.ext
    simp
  rw [he, hn, add_zero]
  -- END PROOF

end LeanLibrary.PhaseIndex
