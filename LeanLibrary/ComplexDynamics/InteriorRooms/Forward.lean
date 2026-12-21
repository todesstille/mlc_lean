module

public import LeanLibrary.ComplexDynamics.InteriorRooms.Defs

public section

namespace LeanLibrary.InteriorRooms

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue

theorem interior_forward (c : ℂ) : MapsTo (quadraticMap c) (interior (filled c)) (interior (filled c)) := by
  -- BEGIN PROOF
  have hs : quadraticMap c '' interior (filled c) ⊆ filled c := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [Function.iterate_one] using (filled_iter_iff c z 1).mpr (interior_subset hz)
  intro z hz
  exact interior_maximal hs (quadratic_open c _ isOpen_interior) ⟨z, hz, rfl⟩
  -- END PROOF

end LeanLibrary.InteriorRooms
