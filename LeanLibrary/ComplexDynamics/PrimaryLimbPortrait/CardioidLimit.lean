module

public import LeanLibrary.ComplexDynamics.PrimaryLimbPortrait.Defs

public section

namespace LeanLibrary.PrimaryLimbPortrait

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness
open LeanLibrary.FixedPairClopen
open LeanLibrary.PrimaryComponent LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.SatelliteAttachment LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension

theorem closed_cardioid_fixed {c : ℂ} (hc : c ∈ closure mainCardioid) :
    ∃ x : ℂ, quadraticMap c x = x ∧ ‖deriv (quadraticMap c) x‖ ≤ 1 := by
  -- BEGIN PROOF
  have hcont : Continuous cardioidParam := by
    unfold cardioidParam
    fun_prop
  have hclosed : IsClosed (cardioidParam '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1 |>.image hcont).isClosed
  have hsub : mainCardioid ⊆ cardioidParam '' closedBall (0 : ℂ) 1 := by
    rw [cardioid_image]
    exact image_mono ball_subset_closedBall
  obtain ⟨b, hb, rfl⟩ := closure_minimal hsub hclosed hc
  refine ⟨b / 2, (cardioid_fixed b).1, ?_⟩
  rw [(cardioid_fixed b).2]
  exact mem_closedBall_zero_iff.mp hb
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
