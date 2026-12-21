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

theorem phase_patch {c : ℂ} {P : Set ℂ} (h : Patch c P) (i : ℕ) : Patch c (petalPhase c P i) := by
  -- BEGIN PROOF
  have hc := (continuous_quadraticMap c).iterate i
  refine ⟨iterate_open c i P h.opened, h.connected.image _ hc.continuousOn, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (interior_forward c).iterate i (h.inside hz)
  -- END PROOF

end LeanLibrary.PetalPhases
