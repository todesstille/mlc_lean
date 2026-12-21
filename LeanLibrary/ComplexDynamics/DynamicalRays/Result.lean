module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Radius
public import LeanLibrary.ComplexDynamics.DynamicalRays.Iteration
public import LeanLibrary.ComplexDynamics.DynamicalRays.Depth
public import LeanLibrary.ComplexDynamics.DynamicalRays.Continuity
public import LeanLibrary.ComplexDynamics.DynamicalRays.Bound
public import LeanLibrary.ComplexDynamics.DynamicalRays.Rescale
public import LeanLibrary.ComplexDynamics.DynamicalRays.Norm
public import LeanLibrary.ComplexDynamics.DynamicalRays.Angle
public import LeanLibrary.ComplexDynamics.DynamicalRays.Iterate

public section
noncomputable section

namespace LeanLibrary.DynamicalRays

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit

variable {g : ℂ → ℂ} {c u : ℂ} {t : ℝ}

theorem ray_iterate (h : ExternalSeries c g) (hu : ‖u‖ = 1) (ht : 0 < t) (n : ℕ) :
    (quadraticMap c)^[n] (dynRay g u t) = dynRay g (squareIter n u) (2^n * t) :=
  iterate_ray h (ray_arg hu ht).1 n (ray_power u t n)

theorem ray_data (h : ExternalSeries c g) (hu : ‖u‖ = 1) :
    ContinuousOn (dynRay g u) (Ioi 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dynRay g u t ∈ closedBall (0 : ℂ) (4 * Real.exp 1) :=
  ⟨ray_continuous_on h (fun _ ht => (ray_arg hu ht).1),
    ray_bounded h (fun _ ht => ray_arg hu ht)⟩

end LeanLibrary.DynamicalRays
