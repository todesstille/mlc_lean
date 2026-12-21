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

theorem phase_returns {c : ℂ} {P : Set ℂ} {n : ℕ} (h : MapsTo ((quadraticMap c)^[n]) P P)
    (i : ℕ) : MapsTo ((quadraticMap c)^[n]) (petalPhase c P i) (petalPhase c P i) := by
  -- BEGIN PROOF
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(quadraticMap c)^[n] z, h hz, Function.Commute.iterate_iterate_self _ i n z⟩
  -- END PROOF

end LeanLibrary.PetalPhases
