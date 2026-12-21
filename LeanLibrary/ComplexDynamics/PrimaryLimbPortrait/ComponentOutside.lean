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

theorem component_outside {p : ℕ} {c : ℂ} (hp : 1 < p) (hc : c ∈ locus p)
    (hl : c ∈ closure mainCardioid → ∃ x : ℂ, quadraticMap c x = x ∧
      ‖deriv (quadraticMap c) x‖ ≤ 1) : c ∈ beyondCardioid := by
  -- BEGIN PROOF
  refine ⟨interior_subset (locus_interior p hc), ?_⟩
  intro hcard
  obtain ⟨x, hx, hle⟩ := hl hcard
  exact (not_le_of_gt (fixed_repels hp hc hx)) hle
  -- END PROOF

end LeanLibrary.PrimaryLimbPortrait
