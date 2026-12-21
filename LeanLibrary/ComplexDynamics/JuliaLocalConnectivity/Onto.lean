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

theorem trace_surjection {f : ℝ → ℂ} {J : Set ℂ} (h : ContinuousOn f argumentInterval)
    (he : f '' argumentInterval = J) :
    ∃ F : ↥argumentInterval → ↥J, Continuous F ∧ Surjective F := by
  -- BEGIN PROOF
  have hm (t : argumentInterval) : f t.val ∈ J := he ▸ mem_image_of_mem f t.property
  refine ⟨fun t => ⟨f t.val, hm t⟩,
    (continuousOn_iff_continuous_domRestrict.mp h).subtype_mk hm, ?_⟩
  intro z
  have hz : z.val ∈ f '' argumentInterval := he.symm ▸ z.property
  obtain ⟨t, ht, htz⟩ := hz
  exact ⟨⟨t, ht⟩, Subtype.ext htz⟩
  -- END PROOF

end LeanLibrary.JuliaLocalConnectivity
