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

theorem combine_halves {a b c : ℂ} {ε : ℝ} (ha : dist a b ≤ ε/2) (hb : dist b c ≤ ε/2) :
    dist a c ≤ ε := by
  -- BEGIN PROOF
  linarith [dist_triangle a b c]
  -- END PROOF

end LeanLibrary.RayTailContraction
