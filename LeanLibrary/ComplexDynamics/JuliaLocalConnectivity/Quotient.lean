module

public import LeanLibrary.ComplexDynamics.JuliaLocalConnectivity.Defs

public section

namespace LeanLibrary.JuliaLocalConnectivity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding
open LeanLibrary.FirstBadScale
open LeanLibrary.UniformRayBand LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
open LeanLibrary.RayAccumulation
open LeanLibrary.FirstArcImages
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.InvariantScale
open LeanLibrary.ThinArcLimit LeanLibrary.ParabolicArcExclusion LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.ParabolicTails
open LeanLibrary.BoundaryParametrization LeanLibrary.QuadraticRigidity LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParabolicRoots LeanLibrary.FixedRayCycle LeanLibrary.HyperbolicLanding
open LeanLibrary.ParabolicLanding
open LeanLibrary.HyperbolicComponents

theorem quotient_local {J : Set ℂ} (hk : CompactSpace ↥argumentInterval)
    (hl : LocallyConnectedSpace ↥argumentInterval) {F : ↥argumentInterval → ↥J}
    (hc : Continuous F) (ho : Surjective F) : LocallyConnectedSpace ↥J := by
  -- BEGIN PROOF
  exact (hc.isClosedMap.isQuotientMap hc ho).isCoinducing.locallyConnectedSpace
  -- END PROOF

end LeanLibrary.JuliaLocalConnectivity
