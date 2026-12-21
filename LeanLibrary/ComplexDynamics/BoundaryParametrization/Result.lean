module

public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Circle
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Level
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Uniform
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Trace
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Representation
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.ImageClosed
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.TraceClosure
public import LeanLibrary.ComplexDynamics.BoundaryParametrization.TraceIn

public section
noncomputable section

namespace LeanLibrary.BoundaryParametrization

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion
open LeanLibrary.QuadraticSecants
open LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster LeanLibrary.ExternalLimits LeanLibrary.DynamicalRays
open LeanLibrary.ExteriorCollar
open LeanLibrary.UniformRayBand
open LeanLibrary.RayTailContraction
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ClosedRay
open LeanLibrary.SeparatedLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential

variable {g : ℂ → ℂ} {c : ℂ}

theorem continuous_landing (h : ExteriorChart c g) (hs : postSeparated c) :
    ContinuousLanding c g := by
  have ht := separated_tails h.toExternalSeries hs
  have hc := continuous_trace (fun _ hw => equipotential_continuous h.toExternalSeries hw)
    (fun _ he => trace_uniform ht he)
  refine ⟨h,fun _ hu => (separated_landing h hs hu).landing,hc,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact trace_in (separated_landing h hs ((circle_properties.2 u).mp hu))
  · intro x hx
    obtain ⟨hx',b,hb,hl⟩ := boundary_approach hx
    have hh := approach_trace (lift_approach h hx' hb hl) (lift_limit h hb hl)
      (fun _ hz => radius_representation hz) (fun _ he => trace_uniform ht he)
    rwa [(trace_closed circle_properties.1 hc).closure_eq] at hh

end LeanLibrary.BoundaryParametrization
