module

public import LeanLibrary.ComplexDynamics.SeparatedLanding.Result
public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Result

@[expose] public section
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

def directionsCircle := sphere (0 : ℂ) 1

structure ContinuousLanding (c : ℂ) (g : ℂ → ℂ) : Prop where
  chart : ExteriorChart c g
  landing : ∀ u : ℂ, ‖u‖ = 1 → Lands g u (traceRay g u)
  continuous : ContinuousOn (traceRay g) directionsCircle
  image : traceRay g '' directionsCircle = juliaBoundary c

end LeanLibrary.BoundaryParametrization
