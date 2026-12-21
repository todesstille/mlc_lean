module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Defs

public section

namespace LeanLibrary.PrimaryLimbComponent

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
open LeanLibrary.LimbPinching
open LeanLibrary.PrimaryRootCut

theorem cardioid_circle_inj {b d : ℂ} (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (he : cardioidParam b = cardioidParam d) : b = d := by
  -- BEGIN PROOF
  have hf : (b - d) * (b + d - 2) = 0 := by
    unfold cardioidParam at he
    linear_combination -4 * he
  rcases mul_eq_zero.mp hf with hbd | hsum
  · exact sub_eq_zero.mp hbd
  · have hre := congrArg Complex.re (sub_eq_zero.mp hsum)
    norm_num at hre
    have hbr := Complex.re_le_norm b
    have hdr := Complex.re_le_norm d
    rw [hb] at hbr
    rw [hd] at hdr
    have hbr' : b.re = 1 := by linarith
    have hdr' : d.re = 1 := by linarith
    have him (z : ℂ) (hn : ‖z‖ = 1) (hr : z.re = 1) : z.im = 0 := by
      have hs := Complex.sq_norm z
      rw [hn, Complex.normSq_apply, hr] at hs
      exact mul_self_eq_zero.mp (by linarith)
    exact Complex.ext (hbr'.trans hdr'.symm) ((him b hb hbr').trans (him d hd hdr').symm)
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
