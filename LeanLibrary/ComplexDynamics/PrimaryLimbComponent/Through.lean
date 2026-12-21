module

public import LeanLibrary.ComplexDynamics.PrimaryLimbComponent.Defs

public section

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

theorem limb_component_outside {b : ℂ} {p : ℕ} {H : Set ℂ} (hp : 1 < p) (h : fullPortrait b p H)
    {z : ℂ} (hz : z ∈ H) : limbThrough H = connectedComponentIn beyondCardioid z := by
  -- BEGIN PROOF
  have hregion := rooted_region h.1
  have hout : H ⊆ beyondCardioid :=
    fun _ hw => component_outside hp (hregion.2.2.1 hw) closed_cardioid_fixed
  apply Set.Subset.antisymm
  · rintro w ⟨S, hs, hsub, hmeet, hw⟩
    have hconn := IsPreconnected.union' hmeet hs hregion.2.1
    exact hconn.subset_connectedComponentIn (Or.inr hz) (union_subset hsub hout) (Or.inl hw)
  · intro w hw
    exact ⟨connectedComponentIn beyondCardioid z, isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _, ⟨z, mem_connectedComponentIn (hout hz), hz⟩, hw⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
