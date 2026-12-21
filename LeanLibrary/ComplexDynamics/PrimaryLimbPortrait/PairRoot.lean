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

theorem pair_matches {p : ℕ} {b c u : ℂ} (hc : c ∈ beyondCardioid)
    (hp : 0 < p) (hb : IsPrimitiveRoot b p) (hu : periodicDirection p u)
    (hk : u ∈ fixedAccess (cardioidParam b) (b/2)) (ht : fixedPair c u) :
    ∃! y, MatchesRoot b c y := by
  -- BEGIN PROOF
  obtain ⟨y, hy, hy2⟩ := ht
  have hyfix := pair_fixed hc.1 hu.1 hy ⟨y, hy, hy2⟩
  have hmatch := root_from_pair hc.1 (primitive_norm hp hb) hp hu hk hy hyfix
    (outside_fixed hc hyfix).1
  exact ⟨y, hmatch, fun z hz => matches_unique hz hmatch ⟨u, hk⟩⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
