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

theorem beta_only {c : ℂ} (hc : c ∈ mandelbrotSet) (hn : c ≠ 1/4) :
    fixedAccess c (betaPoint c) = {1} := by
  -- BEGIN PROOF
  obtain ⟨hl, hf⟩ := beta_lands hc
  exact zero_only hc hf (repelling_fixed hf (canonical_germs hc hn).1).2 hl one_orbit
  -- END PROOF

end LeanLibrary.MarkedPrimaryLimb
