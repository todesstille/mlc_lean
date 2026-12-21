module

public import LeanLibrary.ComplexDynamics.LimbPinching.Defs

public section

namespace LeanLibrary.LimbPinching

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
open LeanLibrary.PrimaryLimbPortrait
open LeanLibrary.ParabolicAccess LeanLibrary.PeriodicLanding
open LeanLibrary.CanonicalFixedMarks
open LeanLibrary.MarkedPrimaryLimb
open LeanLibrary.SemicircleLift LeanLibrary.ParabolicAngleSum LeanLibrary.ClosedRay LeanLibrary.PrimaryPortrait
open LeanLibrary.RootFromRay

theorem unit_at_limit {c : ℂ} (hc : c ∈ closure mainCardioid) (hn : c ∉ mainCardioid) :
    ∃ x, quadraticMap c x = x ∧ ‖deriv (quadraticMap c) x‖ = 1 := by
  -- BEGIN PROOF
  obtain ⟨x, hx, hle⟩ := closed_cardioid_fixed hc
  refine ⟨x, hx, le_antisymm hle (le_of_not_gt ?_)⟩
  intro hlt
  exact hn (mem_mainCardioid_iff.mpr ⟨_, hlt, fixed_multiplier_cardioid hx⟩)
  -- END PROOF

end LeanLibrary.LimbPinching
