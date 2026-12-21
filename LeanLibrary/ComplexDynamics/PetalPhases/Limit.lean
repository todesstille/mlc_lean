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

theorem phase_convergence {c a : ℂ} {P : Set ℂ} {n : ℕ} (hl : sampleConverges c a n P) (i : ℕ) :
    sampleConverges c ((quadraticMap c)^[i] a) n (petalPhase c P i) := by
  -- BEGIN PROOF
  rintro _ ⟨z, hz, rfl⟩
  have hc := (continuous_quadraticMap c).iterate i
  apply ((hc.tendsto a).comp (hl z hz)).congr'
  exact Eventually.of_forall fun k => by
    change (quadraticMap c)^[i] ((quadraticMap c)^[n * k] z) =
      (quadraticMap c)^[n * k] ((quadraticMap c)^[i] z)
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm i]
  -- END PROOF

end LeanLibrary.PetalPhases
