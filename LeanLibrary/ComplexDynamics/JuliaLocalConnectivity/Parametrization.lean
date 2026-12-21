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

theorem angle_onto : anglePoint '' argumentInterval = directionsCircle := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    exact (circle_properties.2 _).mpr (Complex.norm_exp_ofReal_mul_I t)
  · intro u hu
    have hu' := (circle_properties.2 u).mp hu
    refine ⟨u.arg, ⟨(neg_pi_lt_arg u).le, arg_le_pi u⟩, ?_⟩
    simpa only [anglePoint, hu', Complex.ofReal_one, one_mul] using norm_mul_exp_arg_mul_I u
  -- END PROOF

end LeanLibrary.JuliaLocalConnectivity
