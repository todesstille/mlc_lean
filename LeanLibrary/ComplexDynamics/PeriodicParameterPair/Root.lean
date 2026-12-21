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

theorem grid_self {n : ℕ} {c : ℂ} (hr : Parabolic n c) : c ∈ rootGrid n := by
  -- BEGIN PROOF
  exact (mem_root_grid (parabolic_positive hr)).mpr ⟨n, hr, dvd_refl n⟩
  -- END PROOF

end LeanLibrary.PeriodicParameterPair
