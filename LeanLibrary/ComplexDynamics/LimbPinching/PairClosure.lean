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

theorem pair_at_outside_limit {p : ℕ} {u c : ℂ} (hp : 0 < p) (hu : periodicDirection p u)
    (hn : u ≠ u^2) (hc : c ∈ beyondCardioid) (hl : c ∈ closure (pairRegion u)) :
    fixedPair c u := by
  -- BEGIN PROOF
  by_contra hn'
  have hf : ∃ᶠ d in 𝓝[beyondCardioid] c, d ∈ pairRegion u := by
    apply frequently_nhdsWithin_iff.mpr
    exact (mem_closure_iff_frequently.mp hl).mono fun _ hd => ⟨hd, hd.1⟩
  obtain ⟨d, hd, hn''⟩ := (hf.and_eventually (nonpair_stable hc hp hu hn hn')).exists
  exact hn'' hd.2
  -- END PROOF

end LeanLibrary.LimbPinching
