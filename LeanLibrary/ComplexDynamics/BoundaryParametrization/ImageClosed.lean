module

public import LeanLibrary.ComplexDynamics.BoundaryParametrization.Defs

public section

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

theorem trace_closed {g : ℂ → ℂ} (hk : IsCompact directionsCircle) (hc : ContinuousOn (traceRay g) directionsCircle) :
    IsClosed (traceRay g '' directionsCircle) := by
  -- BEGIN PROOF
  exact (hk.image_of_continuousOn hc).isClosed
  -- END PROOF

end LeanLibrary.BoundaryParametrization
