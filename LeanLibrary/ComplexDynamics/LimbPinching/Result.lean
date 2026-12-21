module

public import LeanLibrary.ComplexDynamics.LimbPinching.Outside
public import LeanLibrary.ComplexDynamics.LimbPinching.Unit
public import LeanLibrary.ComplexDynamics.LimbPinching.Frequent
public import LeanLibrary.ComplexDynamics.LimbPinching.UnitReturn
public import LeanLibrary.ComplexDynamics.LimbPinching.Compare
public import LeanLibrary.ComplexDynamics.LimbPinching.RootClosure
public import LeanLibrary.ComplexDynamics.LimbPinching.Includes
public import LeanLibrary.ComplexDynamics.LimbPinching.PairClosure

public section
noncomputable section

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

variable {H : Set ℂ} {p : ℕ} {b c u : ℂ}

theorem pinching (hp : 1 < p) (hb : IsPrimitiveRoot b p) (hu : exactDirection p u)
    (hk : u ∈ fixedAccess (cardioidParam b) (b/2)) (hc : c ∈ closure mainCardioid)
    (hl : c ∈ closure (pairRegion u)) : c = cardioidParam b := by
  have hp' : 0 < p := by omega
  have hn := nontrivial_direction hp hu
  obtain ⟨x,hx,hd⟩ := unit_at_limit hc (limit_not_inside hl)
  have he := specialize_pair hc hx hd hp' hu.1 hn (pair_frequent hl)
  exact compare_roots hp' hb hu.1 hk hc hx hd he (unit_ray_return hc hp' hu.1 hn hx he)

theorem limb_pinches (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H) :
    closure (limbThrough H) ∩ closure mainCardioid = {cardioidParam b} := by
  obtain ⟨v,hv,hk⟩ := root_access_witness (by omega : 0 < p) hb
  apply Subset.antisymm
  · intro d hd
    exact pinching hp hb hv hk hd.2 (closure_mono (limb_in_region hp hb h hk) hd.1)
  · apply singleton_subset_iff.mpr
    exact ⟨closure_mono (component_in_limb hp h) (attachment_closure h),
      (pair_root_limit (primitive_norm (by omega : 0 < p) hb)).1⟩

end LeanLibrary.LimbPinching
