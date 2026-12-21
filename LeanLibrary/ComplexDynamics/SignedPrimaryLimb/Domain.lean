module

public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Defs

public section

namespace LeanLibrary.SignedPrimaryLimb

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
open LeanLibrary.PrimaryLimbComponent

theorem side_domain {b c : ℂ} {p : ℕ} {H : Set ℂ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hc : c ∈ attachedSide b H) : c ∈ mandelbrotSet ∧ c ≠ 1/4 := by
  -- BEGIN PROOF
  rcases Set.mem_insert_iff.mp hc with he | hl
  · rw [he]
    have hn := primitive_norm (by omega : 0 < p) hb
    exact ⟨(cardioid_limit (pair_root_limit hn).1).1,
      root_not_cusp hp hb (fun _ hx => multiple_at_cusp hx)⟩
  · have ho := limb_outside hl
    exact ⟨ho.1, outside_not_cusp ho⟩
  -- END PROOF

end LeanLibrary.SignedPrimaryLimb
