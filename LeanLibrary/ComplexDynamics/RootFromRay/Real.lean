module

public import LeanLibrary.ComplexDynamics.RootFromRay.Defs

public section

namespace LeanLibrary.RootFromRay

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

theorem tip_real {c x u : ℂ} {g : ℂ → ℂ} (h : RayEnd c g u x) (hx : ‖2*x‖ = 1) :
    (logTip g x (squareIter 0 u)).re = 0 := by
  -- BEGIN PROOF
  have hx0 : x ≠ 0 := by
    intro hzero
    simp [hzero] at hx
  have he := congrArg norm (lift_exp h hx0)
  rw [Complex.norm_exp, norm_mul, hx, h.unit, one_mul] at he
  simpa only [squareIter, pow_zero, pow_one] using
    Real.exp_injective (he.trans Real.exp_zero.symm)
  -- END PROOF

end LeanLibrary.RootFromRay
