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

theorem inside_frontier (c : ℂ) : frontier (interior (filled c)) ⊆ juliaBoundary c := by
  -- BEGIN PROOF
  rw [juliaBoundary, frontier, frontier, interior_interior]
  exact sdiff_subset_sdiff_left (closure_mono interior_subset)
  -- END PROOF

end LeanLibrary.InteriorRooms
