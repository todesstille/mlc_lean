module

public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Defs

public section

namespace LeanLibrary.PrimitiveDynamicAccess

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
open LeanLibrary.CriticalRoomCycle
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicTails
open LeanLibrary.CanonicalRays LeanLibrary.BoundaryParametrization LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.RootAccess LeanLibrary.RoomReturnOrder

theorem move_unit_time {n : ℕ} {c x : ℂ} (h : UnitTime c x n) (i : ℕ) :
    UnitTime c ((quadraticMap c)^[i] x) n := by
  -- BEGIN PROOF
  refine ⟨h.1, ?_, (LeanLibrary.ClosedComponents.cyclic_value h.2.1 i).trans h.2.2⟩
  rw [← iterate_add_apply, Nat.add_comm n i, iterate_add_apply, h.2.1]
  -- END PROOF

end LeanLibrary.PrimitiveDynamicAccess
