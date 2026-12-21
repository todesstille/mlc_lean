module

public import LeanLibrary.ComplexDynamics.ExternalLimits.Defs

public section

namespace LeanLibrary.ExternalLimits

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

theorem cluster_at_one {g f : ℂ → ℂ} {s : ℕ → ℕ} {a : ℕ → ℂ} {x : ℂ}
    (hf : Cluster g a s f)
    (hx : Tendsto (fun n => externalPoint g (a n)) atTop (𝓝 x)) :
    f 1 = x := by
  -- BEGIN PROOF
  have hf' : Tendsto (fun n ↦ externalPoint g (a (s n))) atTop (𝓝 (f 1)) := by
    simpa only [rescale_one] using hf.limit.tendsto_at right_properties.2.2
  exact tendsto_nhds_unique hf' (hx.comp hf.increasing.tendsto_atTop)
  -- END PROOF

end LeanLibrary.ExternalLimits
