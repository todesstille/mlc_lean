module

public import LeanLibrary.ComplexDynamics.ParabolicLanding.Defs

public section

namespace LeanLibrary.ParabolicLanding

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

theorem tail_trace {g : ℂ → ℂ} {c : ℂ} (h : ExteriorChart c g) (ht : uniformTails g) :
    ContinuousLanding c g := by
  -- BEGIN PROOF
  have hend (u : ℂ) (hu : ‖u‖ = 1) : RayEnd c g u (traceRay g u) :=
    ⟨h, hu, trace_lands (ray_cauchy ht hu)⟩
  have hc := continuous_trace (fun _ hw => equipotential_continuous h.toExternalSeries hw)
    (fun _ he => trace_uniform ht he)
  refine ⟨h, fun u hu => (hend u hu).landing, hc, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact trace_in (hend u ((circle_properties.2 u).mp hu))
  · intro x hx
    obtain ⟨hx', b, hb, hl⟩ := boundary_approach hx
    have hh := approach_trace (lift_approach h hx' hb hl) (lift_limit h hb hl)
      (fun _ hz => radius_representation hz) (fun _ he => trace_uniform ht he)
    rwa [(trace_closed circle_properties.1 hc).closure_eq] at hh
  -- END PROOF

end LeanLibrary.ParabolicLanding
