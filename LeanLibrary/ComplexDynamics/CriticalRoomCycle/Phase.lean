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

theorem find_critical {n : ℕ} [NeZero n] {U : Fin n → Set ℂ} {c : ℂ} (h : RoomFamily c U)
    (hf : ∀ i, MapsTo (quadraticMap c) (U i) (U (nextIndex i)))
    (hc : c ∈ ⋃ i, U i) (hp : ∀ j : Fin n, ∃ i, nextIndex i = j)
    (hl : ∀ i, c ∈ U (nextIndex i) → MapsTo (quadraticMap c) (U i) (U (nextIndex i)) →
      (0:ℂ) ∈ U i) : ∃ i, (0:ℂ) ∈ U i := by
  -- BEGIN PROOF
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  obtain ⟨i, hi⟩ := hp j
  exact ⟨i, hl i (hi.symm ▸ hj) (hf i)⟩
  -- END PROOF

end LeanLibrary.CriticalRoomCycle
