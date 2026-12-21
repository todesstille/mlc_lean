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

theorem component_bound (c b : ℂ) : Bornology.IsBounded (connectedComponentIn (interior (filled c)) b) := by
  -- BEGIN PROOF
  exact (filled_compact c).isBounded.subset
    ((connectedComponentIn_subset _ _).trans interior_subset)
  -- END PROOF

end LeanLibrary.InteriorRooms
