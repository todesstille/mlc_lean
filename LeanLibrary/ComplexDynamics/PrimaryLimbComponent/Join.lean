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

theorem equal_through {H K : Set ℂ} (hs : IsConnected (limbThrough H)) (ht : IsConnected (limbThrough K))
    (hh : H.Nonempty) (hk : K.Nonempty) (hi : H ⊆ limbThrough H) (hj : K ⊆ limbThrough K)
    (hn : (limbThrough H ∩ limbThrough K).Nonempty) : limbThrough H = limbThrough K := by
  -- BEGIN PROOF
  have hc := IsPreconnected.union' hn hs.isPreconnected ht.isPreconnected
  have hsub : limbThrough H ∪ limbThrough K ⊆ beyondCardioid :=
    union_subset (fun _ hw => limb_outside hw) (fun _ hw => limb_outside hw)
  obtain ⟨x, hx⟩ := hh
  obtain ⟨y, hy⟩ := hk
  apply Subset.antisymm
  · intro w hw
    exact ⟨_, hc, hsub, ⟨y, Or.inr (hj hy), hy⟩, Or.inl hw⟩
  · intro w hw
    exact ⟨_, hc, hsub, ⟨x, Or.inl (hi hx), hx⟩, Or.inr hw⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
