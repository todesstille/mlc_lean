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

theorem root_not_cusp {b : ℂ} {p : ℕ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (he : ∀ x : ℂ, quadraticMap (1/4) x = x → deriv (quadraticMap (1/4)) x = 1) :
    cardioidParam b ≠ 1/4 := by
  -- BEGIN PROOF
  intro hc
  obtain ⟨hf, hd⟩ := cardioid_fixed b
  rw [hc] at hf hd
  exact (unit_root hp hb).2 (hd.symm.trans (he _ hf))
  -- END PROOF

end LeanLibrary.MarkedPrimaryLimb
