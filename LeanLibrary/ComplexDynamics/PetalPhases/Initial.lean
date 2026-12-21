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

theorem petal_patch {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) (hn : 0 < n) :
    Patch c C.petal := by
  -- BEGIN PROOF
  have ho := chart_petal_open C
  refine ⟨ho, petal_connected C, interior_maximal ?_ ho⟩
  intro z hz
  exact visits_inside hn (chart_converges C) ⟨0, by simpa only [iterate_zero_apply] using hz⟩
  -- END PROOF

end LeanLibrary.PetalPhases
