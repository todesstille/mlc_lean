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

theorem punctured_component {H : Set ℂ} {p : ℕ} {z b : ℂ} (hp : 1 < p) (hb : IsPrimitiveRoot b p)
    (h : fullPortrait b p H) (hz : z ∈ H) (hs : IsConnected (limbThrough H)) :
    limbThrough H = connectedComponentIn (mandelbrotSet \ {cardioidParam b}) z := by
  -- BEGIN PROOF
  have hroot := cardioid_boundary (primitive_norm (by omega : 0 < p) hb) cardioid_image
  have hsub : limbThrough H ⊆ mandelbrotSet \ {cardioidParam b} := by
    intro w hw
    refine ⟨(limb_outside hw).1, ?_⟩
    intro hm
    have he := Set.mem_singleton_iff.mp hm
    exact side_disjoint hw (he.symm ▸ hroot)
  have hz' := hsub (component_in_limb hp h hz)
  apply Subset.antisymm
  · exact hs.isPreconnected.subset_connectedComponentIn (component_in_limb hp h hz) hsub
  · apply connected_limb hp hb h isPreconnected_connectedComponentIn
    · exact fun _ hw => (connectedComponentIn_subset (mandelbrotSet \ {cardioidParam b}) z hw).1
    · exact ⟨z, mem_connectedComponentIn hz', hz⟩
    · intro hm
      exact (connectedComponentIn_subset (mandelbrotSet \ {cardioidParam b}) z hm).2 (Set.mem_singleton _)
  -- END PROOF

end LeanLibrary.PrimaryLimbComponent
