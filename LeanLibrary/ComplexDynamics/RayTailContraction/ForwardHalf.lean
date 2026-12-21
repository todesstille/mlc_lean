module

public import LeanLibrary.ComplexDynamics.RayTailContraction.Defs

public section

namespace LeanLibrary.RayTailContraction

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

theorem half_from_image {f : ℂ → ℂ} {a b : ℂ} {ε : ℝ} (he : 0 < ε)
    (hx : expandsAt f (2*ε) a) (ha : dist a b ≤ ε) (hb : dist (f a) (f b) ≤ ε) :
    dist a b ≤ ε/2 := by
  -- BEGIN PROOF
  have h := hx b (by linarith)
  linarith
  -- END PROOF

end LeanLibrary.RayTailContraction
