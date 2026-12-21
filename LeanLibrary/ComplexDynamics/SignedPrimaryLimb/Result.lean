module

public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Domain
public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Nonzero
public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Parameter
public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Transfer
public import LeanLibrary.ComplexDynamics.SignedPrimaryLimb.Cut

public section
noncomputable section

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

variable {p : ℕ} {a : ℝ} {b : ℂ}

theorem unique_signed_limb (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (hs : signedPortrait b p a) : ∃! H, signedLimb b p a H := by
  obtain ⟨H,h,hu⟩ := unique_primary_component hp hb
  obtain ⟨z,hz⟩ := h.2.1
  obtain ⟨hk,ht⟩ := (component_after_cut hp hb h hz).2.2
  refine ⟨H,⟨h,hk,ht,fun _ => side_component hp hb h,?_⟩,fun _ h' => hu _ h'.1⟩
  intro c hc
  obtain ⟨hM,hn⟩ := side_domain hp hb hc
  obtain ⟨he,hm⟩ := side_portrait hp hb h hc
  have hf := alpha_fixed hM
  exact ⟨hM,side_nonzero (primitive_norm (by omega : 0 < p) hb) hm,hf,
    side_root_iff hf (root_alpha hp hb),multiplier_germ hM hn,side_ray_list hs he⟩

theorem signed_closed_limbs (hp : 1 < p) :
    (∃! H, signedLimb (primaryMultiplier p) p (firstAngle p) H) ∧
    (∃! H, signedLimb (internalRotation (-(1/(p:ℝ)))) p (-firstAngle p) H) :=
  ⟨unique_signed_limb hp (primitive_primary hp) (positive_portrait hp),
   unique_signed_limb hp (negative_order hp) (negative_portrait hp)⟩

end LeanLibrary.SignedPrimaryLimb
