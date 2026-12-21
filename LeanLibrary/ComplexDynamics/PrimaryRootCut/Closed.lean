module

public import LeanLibrary.ComplexDynamics.PrimaryRootCut.Defs

public section

namespace LeanLibrary.PrimaryRootCut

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

theorem region_closed_except {b u : ℂ} {p : ℕ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hu : exactDirection p u) (hk : u ∈ fixedAccess (cardioidParam b) (b/2)) :
    closure (pairRegion u) ⊆ insert (cardioidParam b) (pairRegion u) := by
  -- BEGIN PROOF
  intro c hc
  by_cases hcard : c ∈ closure mainCardioid
  · exact mem_insert_iff.mpr (Or.inl (pinching hp hb hu hk hcard hc))
  · have hsub : pairRegion u ⊆ mandelbrotSet := fun _ hd => hd.1.1
    have hbeyond : c ∈ beyondCardioid := ⟨closure_minimal hsub isClosed_mandelbrotSet hc, hcard⟩
    exact mem_insert_iff.mpr (Or.inr ⟨hbeyond,
      pair_at_outside_limit (Nat.zero_lt_of_lt hp) hu.1 (nontrivial_direction hp hu) hbeyond hc⟩)
  -- END PROOF

end LeanLibrary.PrimaryRootCut
