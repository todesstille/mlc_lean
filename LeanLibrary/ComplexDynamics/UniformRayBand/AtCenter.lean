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

theorem cluster_center {g f : ℂ → ℂ} {a : ℕ → ℂ} {s : ℕ → ℕ} (hf : Cluster g a s f) :
    Tendsto (fun n => externalPoint g (a (s n))) atTop (𝓝 (f 1)) := by
  -- BEGIN PROOF
  exact (hf.limit.tendsto_at right_properties.2.2).congr'
    (Eventually.of_forall fun n => rescale_one g (a (s n)))
  -- END PROOF

end LeanLibrary.UniformRayBand
