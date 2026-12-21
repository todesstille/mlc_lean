module

public import LeanLibrary.ComplexDynamics.PetalPhases.Defs

public section

namespace LeanLibrary.PetalPhases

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

theorem petal_wrap {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) {i : ℕ} (hi : i+1 = n) :
    MapsTo (quadraticMap c) (petalPhase c C.petal i) (petalPhase c C.petal 0) := by
  -- BEGIN PROOF
  rintro _ ⟨z, hz, rfl⟩
  have he : quadraticMap c ((quadraticMap c)^[i] z) = (quadraticMap c)^[n] z := by
    rw [← hi, Function.iterate_succ_apply']
  rw [he]
  exact ⟨_, petal_returns C hz, Function.iterate_zero_apply _ _⟩
  -- END PROOF

end LeanLibrary.PetalPhases
