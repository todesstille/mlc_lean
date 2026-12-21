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

theorem index_cases {n : ℕ} [NeZero n] (hn : 1 < n) (i : Fin n) :
    (nextIndex i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (nextIndex i).val = 0) := by
  -- BEGIN PROOF
  rw [nextIndex, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · change i.val + 1 = n at h
    exact Or.inr ⟨h, by rw [h, Nat.mod_self]⟩
  -- END PROOF

end LeanLibrary.PhaseIndex
