module

public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.Cusp
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.RootNotCusp
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.SideNotCusp
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.ZeroOnly
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.Identify
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.Side
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.RootValue
public import LeanLibrary.ComplexDynamics.MarkedPrimaryLimb.RootMatch

public section
noncomputable section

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

variable {H : Set ℂ} {b c : ℂ} {p : ℕ}

theorem root_alpha (hp : 1 < p) (hb : IsPrimitiveRoot b p) :
    alphaPoint (cardioidParam b) = b/2 := by
  obtain ⟨v,hv,hl⟩ := root_access_witness (by omega : 0 < p) hb
  have hc := (cardioid_limit (pair_root_limit (primitive_norm (by omega : 0 < p) hb)).1).1
  have hβ := beta_only hc (root_not_cusp hp hb (fun _ => multiple_at_cusp))
  exact alpha_of_pair hc (cardioid_fixed b).1 hβ hl (nontrivial_direction hp hv)

theorem limb_alpha (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hc : c ∈ limbThrough H) : MatchesRoot b c (alphaPoint c) := by
  obtain ⟨x,hx,_⟩ := limb_portrait hp hb h hc
  have ho := limb_outside hc
  have hβ := beta_only ho.1 (outside_not_cusp ho)
  exact canonical_match hp hb ho hx hβ (fun _ hu => alpha_of_pair ho.1 hx.fixed hβ hu)

theorem side_portrait (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hc : c ∈ attachedSide b H) :
    fixedAccess c (alphaPoint c) = fixedAccess (cardioidParam b) (b/2) ∧
      (dividingMultiplier c = b ∨ 1 < ‖dividingMultiplier c‖) := by
  rcases hc with rfl | hd
  · rw [root_alpha hp hb]
    exact ⟨rfl,Or.inl (alpha_multiplier (root_alpha hp hb))⟩
  · have hh := limb_alpha hp hb h hd
    exact ⟨hh.portrait,Or.inr (by rw [← (fixed_multiplier hh.fixed).1]; exact hh.repelling)⟩

end LeanLibrary.MarkedPrimaryLimb
