module

public import LeanLibrary.ComplexDynamics.RayAccumulation.Approach
public import LeanLibrary.ComplexDynamics.RayAccumulation.Boundary
public import LeanLibrary.ComplexDynamics.RayAccumulation.Power
public import LeanLibrary.ComplexDynamics.RayAccumulation.Scale
public import LeanLibrary.ComplexDynamics.RayAccumulation.Iterate
public import LeanLibrary.ComplexDynamics.RayAccumulation.Ratio
public import LeanLibrary.ComplexDynamics.RayAccumulation.Rescale
public import LeanLibrary.ComplexDynamics.RayAccumulation.Constant

public section
noncomputable section

namespace LeanLibrary.RayAccumulation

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
open LeanLibrary.DynamicalRays

variable {c u x : ℂ} {g : ℂ → ℂ} {m n : ℕ}

theorem endpoint_equation (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (he : squareIter m u = squareIter n u)
    (hx : x ∈ endPoints (dynRay g u)) :
    (quadraticMap c)^[m] x = (quadraticMap c)^[n] x := by
  obtain ⟨t,ht,hl,hx'⟩ := sample_endpoint hx
  obtain ⟨htm,hlm⟩ := scale_depths ht hl m
  have hv := power_direction_norm hu m
  have ha := ray_approach hv htm hlm
  refine same_limit_constant h ha (ratio_right m n) (iterate_limit h hu ht hx' m) ?_
  apply (iterate_limit h hu ht hx' n).congr'
  exact Eventually.of_forall (fun k => (compare_radii he (ray_arg hv (htm k)).2 g).symm)

end LeanLibrary.RayAccumulation
