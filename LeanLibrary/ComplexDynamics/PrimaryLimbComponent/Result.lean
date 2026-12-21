module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Through
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Connected
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Punctured
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Closure
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Compact
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Join
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Disjoint
public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Injective

public section
noncomputable section

namespace LeanLibrary.PrimaryLimbComponent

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

variable {H K : Set ℂ} {p q : ℕ} {b d z : ℂ}

theorem connected_through (hp : 1 < p) (h : fullPortrait b p H) :
    IsConnected (limbThrough H) := by
  obtain ⟨a,ha⟩ := h.2.1
  exact limb_connected ha (limb_component_outside hp h ha)
    (fun _ hz => limb_outside (component_in_limb hp h hz))

theorem component_after_cut (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hz : z ∈ H) :
    limbThrough H = connectedComponentIn (mandelbrotSet \ {cardioidParam b}) z ∧
    closure (limbThrough H) = attachedSide b H ∧
    IsCompact (attachedSide b H) ∧ IsConnected (attachedSide b H) := by
  have hs := connected_through hp h
  have he := limb_closure hp hb h hs
  exact ⟨punctured_component hp hb h hz hs,he,closed_side_compact hs he⟩

theorem distinct_limbs (hp : 1 < p) (hb : IsPrimitiveRoot b p) (h : fullPortrait b p H)
    (hq : 1 < q) (hd : IsPrimitiveRoot d q) (k : fullPortrait d q K) (hn : b ≠ d) :
    Disjoint (attachedSide b H) (attachedSide d K) := by
  have hv := primitive_norm (by omega : 0 < p) hb
  have hw := primitive_norm (by omega : 0 < q) hd
  exact disjoint_sides (pair_root_limit hv).1 (pair_root_limit hw).1
    (fun he => hn (cardioid_circle_inj hv hw he))
    (equal_through (connected_through hp h) (connected_through hq k) h.2.1 k.2.1
      (component_in_limb hp h) (component_in_limb hq k))
    (limb_pinches hp hb h) (limb_pinches hq hd k)

end LeanLibrary.PrimaryLimbComponent
