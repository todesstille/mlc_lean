module

public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Defs

public section

namespace LeanLibrary.PeriodicParameterPair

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
open LeanLibrary.CriticalRoomCycle
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicTails
open LeanLibrary.CanonicalRays LeanLibrary.BoundaryParametrization LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.RootAccess LeanLibrary.RoomReturnOrder
open LeanLibrary.PrimitiveDynamicAccess
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.RayBudget LeanLibrary.ParameterFibers

theorem grid_all_periods {n : ℕ} {c : ℂ} (hr : Parabolic n c) :
    parameterAccess c = (↑(gridFiber n c) : Set ℂ) := by
  -- BEGIN PROOF
  have hn := parabolic_positive hr
  ext u
  change u ∈ parameterAccess c ↔ u ∈ gridFiber n c
  rw [mem_grid_fiber hn]
  constructor
  · rintro ⟨hl, k, hk, hu⟩
    obtain ⟨x, hx, ht⟩ := (landing_parabolic hk hu hl).2.1
    exact ⟨((parabolic_all_angles hr ht).2.2.2 u ⟨hu.1, hx⟩).1, hl⟩
  · rintro ⟨hu, hl⟩
    exact ⟨hl, n, hn, hu⟩
  -- END PROOF

end LeanLibrary.PeriodicParameterPair
