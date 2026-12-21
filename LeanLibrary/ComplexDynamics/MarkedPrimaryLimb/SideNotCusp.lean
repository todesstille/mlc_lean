module

public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.Defs

public section

namespace LeanLibrary.MarkedPrimaryLimb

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

theorem outside_not_cusp {c : ℂ} (hc : c ∈ beyondCardioid) : c ≠ 1/4 := by
  -- BEGIN PROOF
  have hb := cardioid_boundary (norm_one : ‖(1 : ℂ)‖ = 1) cardioid_image
  have he : cardioidParam 1 = (1 / 4 : ℂ) := by norm_num [cardioidParam]
  rw [he] at hb
  exact fun hc' => hc.2 (hc'.symm ▸ hb)
  -- END PROOF

end LeanLibrary.MarkedPrimaryLimb
