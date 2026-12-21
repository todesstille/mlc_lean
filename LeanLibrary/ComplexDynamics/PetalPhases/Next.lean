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

theorem petal_next (c : ℂ) (P : Set ℂ) (i : ℕ) :
    MapsTo (quadraticMap c) (petalPhase c P i) (petalPhase c P (i+1)) := by
  -- BEGIN PROOF
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz, Function.iterate_succ_apply' _ _ _⟩
  -- END PROOF

end LeanLibrary.PetalPhases
