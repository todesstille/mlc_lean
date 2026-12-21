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

theorem component_limb {H : Set ℂ} {b : ℂ} {p : ℕ} (h : fullPortrait b p H)
    (ho : H ⊆ beyondCardioid) : H ⊆ limbThrough H := by
  -- BEGIN PROOF
  intro c hc
  exact ⟨H, (rooted_region h.1).2.1, ho, ⟨c, hc, hc⟩, hc⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
