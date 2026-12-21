module

public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Access
public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Root
public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Cusp
public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Exact
public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Pair
public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Unique

public section
noncomputable section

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

variable {n : ℕ} {c u : ℂ}

theorem cusp_access : parameterAccess (1/4) = {1} := by
  rw [grid_all_periods cusp_parabolic,(cusp_fiber (by decide : 0 < 1)).2]
  simp

theorem periodic_parameter_pair (hr : Parabolic n c) (hn : 1 < n) :
    (parameterAccess c).ncard = 2 ∧ ∀ v ∈ parameterAccess c, exactDirection n v := by
  have hp := parabolic_positive hr
  have ha : TwoAccessUpTo n := fun _ hk _ => primitive_dynamic_access hk
  have he := grid_all_periods hr
  refine ⟨?_,all_exact hr he⟩
  rw [he,Set.ncard_coe_finset]
  exact exact_budget hp ha (grid_self hr) (nontrivial_root hr hn)

theorem unique_companion (hn : 1 < n) (hu : exactDirection n u) (hl : ParameterLands u c) :
    ∃! v, v ∈ parameterAccess c ∧ v ≠ u := by
  have hr := parameter_ray_formal (show 0 < n by omega) hu hl
  exact companion_unique ⟨hl,n,parabolic_positive hr,hu.1⟩
    (access_pair (periodic_parameter_pair hr hn).1)

end LeanLibrary.PeriodicParameterPair
