module

public import LeanLibrary.ComplexDynamics.UniformRayBand.Defs

public section

namespace LeanLibrary.UniformRayBand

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

theorem cluster_close {a b : ℕ → ℂ} {x : ℂ} {U : Set ℂ} {ε : ℝ} (ho : IsOpen U)
    (hx : x ∈ U) (he : 0 < ε) (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x)) :
    ∃ n, a n ∈ U ∧ dist (a n) (b n) < ε := by
  -- BEGIN PROOF
  have hd : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
    simpa only [dist_self] using ha.dist hb
  exact ((ha.eventually (ho.mem_nhds hx)).and (hd.eventually (Iio_mem_nhds he))).exists
  -- END PROOF

end LeanLibrary.UniformRayBand
