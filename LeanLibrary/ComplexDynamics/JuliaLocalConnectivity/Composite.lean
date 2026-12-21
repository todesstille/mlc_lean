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

theorem angle_trace {g : ℂ → ℂ} {c : ℂ} (h : ContinuousLanding c g)
    (he : anglePoint '' argumentInterval = directionsCircle) :
    ContinuousOn (traceRay g ∘ anglePoint) argumentInterval ∧
      (traceRay g ∘ anglePoint) '' argumentInterval = juliaBoundary c := by
  -- BEGIN PROOF
  have hc : Continuous anglePoint := by
    unfold anglePoint
    fun_prop
  have hm : MapsTo anglePoint argumentInterval directionsCircle := by
    rw [← he]
    exact mapsTo_image _ _
  refine ⟨h.continuous.comp hc.continuousOn hm, ?_⟩
  rw [Set.image_comp, he, h.image]
  -- END PROOF

end LeanLibrary.JuliaLocalConnectivity
