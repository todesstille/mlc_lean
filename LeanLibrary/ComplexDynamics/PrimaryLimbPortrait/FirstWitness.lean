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

theorem limb_witness {H : Set ℂ} {b d : ℂ} {p : ℕ} (h : fullPortrait b p H) (hd : d ∈ limbThrough H) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ beyondCardioid ∧ d ∈ S ∧
      ∃ c ∈ S, ∃ x, MatchesRoot b c x := by
  -- BEGIN PROOF
  obtain ⟨S, hconn, hsub, ⟨c, hcS, hcH⟩, hdS⟩ := hd
  obtain ⟨x, hx, _⟩ := (h.2.2 c hcH).exists
  exact ⟨S, hconn, hsub, hdS, c, hcS, x, hx⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
