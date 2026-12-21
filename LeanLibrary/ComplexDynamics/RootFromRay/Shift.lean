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

theorem balanced_shift {p : ℕ} {L M : ℕ → ℂ} (hp : 0 < p)
    (hL : ∑ i ∈ Finset.range p, (L i).im = 0)
    (hM : ∑ i ∈ Finset.range p, (M i).im = 0)
    (he : ∀ i, L i - L 0 = M i - M 0) : (L 0).im = (M 0).im := by
  -- BEGIN PROOF
  have hsum : (∑ i ∈ Finset.range p, ((L i).im - (L 0).im)) =
      ∑ i ∈ Finset.range p, ((M i).im - (M 0).im) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Complex.sub_im] using congrArg Complex.im (he i)
  simp only [Finset.sum_sub_distrib, hL, hM, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, zero_sub, neg_inj] at hsum
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0) hsum
  -- END PROOF

end LeanLibrary.RootFromRay
