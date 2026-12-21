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

theorem index_distinct {n : ℕ} [NeZero n] (o : Fin n) (he : ∀ k : ℕ, nextIndex^[k] o = o + (k : Fin n)) :
    ∀ k : ℕ, 0 < k → k < n → nextIndex^[k] o ≠ o := by
  -- BEGIN PROOF
  intro k hk hkn h
  rw [he k, ← add_zero o] at h
  have hz : (k : Fin n) = 0 := by
    apply add_left_cancel (a := o)
    simpa only [add_zero] using h
  have hv := congrArg Fin.val hz
  simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hkn] at hv
  exact hk.ne' hv
  -- END PROOF

end LeanLibrary.PhaseIndex
