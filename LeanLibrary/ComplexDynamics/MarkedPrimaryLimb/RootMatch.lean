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

theorem canonical_match {p : ℕ} {c b x : ℂ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hc : c ∈ beyondCardioid) (hx : MatchesRoot b c x)
    (hβ : fixedAccess c (betaPoint c) = {1})
    (hi : ∀ u ∈ fixedAccess c x, u ≠ u^2 → alphaPoint c = x) :
    MatchesRoot b c (alphaPoint c) := by
  -- BEGIN PROOF
  obtain ⟨u, hu, hm⟩ := root_access_witness (zero_lt_one.trans hp) hb
  have hc' : u ∈ fixedAccess c x := hx.portrait.symm ▸ hm
  rw [hi u hc' (nontrivial_direction hp hu)]
  exact hx
  -- END PROOF

end LeanLibrary.MarkedPrimaryLimb
