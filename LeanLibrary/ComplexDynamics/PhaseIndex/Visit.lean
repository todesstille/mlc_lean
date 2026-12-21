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

theorem index_visit {n : ℕ} [NeZero n] (o i : Fin n) (he : ∀ k : ℕ, nextIndex^[k] o = o + (k : Fin n)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ nextIndex^[k] o = i := by
  -- BEGIN PROOF
  have hs : o + ((i - o).val : Fin n) = i := by
    rw [Fin.cast_val_eq_self, add_comm o, sub_add_cancel]
  by_cases hk : (i - o).val = 0
  · rw [hk, Fin.natCast_zero, add_zero] at hs
    exact ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), le_rfl, by simpa only [he, Fin.natCast_self, add_zero] using hs⟩
  · exact ⟨(i - o).val, Nat.pos_of_ne_zero hk, (i - o).isLt.le, (he _).trans hs⟩
  -- END PROOF

end LeanLibrary.PhaseIndex
