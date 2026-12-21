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

theorem limb_connected {H : Set ℂ} {z : ℂ} (hz : z ∈ H)
    (he : limbThrough H = connectedComponentIn beyondCardioid z)
    (ho : H ⊆ beyondCardioid) : IsConnected (limbThrough H) := by
  -- BEGIN PROOF
  rw [he]
  exact ⟨⟨z, mem_connectedComponentIn (ho hz)⟩, isPreconnected_connectedComponentIn⟩
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
