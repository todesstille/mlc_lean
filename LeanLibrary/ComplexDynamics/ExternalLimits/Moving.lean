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

theorem cluster_at_shift {g f : ℂ → ℂ} {s : ℕ → ℕ} {a b : ℕ → ℂ} {c w y : ℂ}
    (h : ExternalSeries c g) (ha : Approach a) (hf : Cluster g a s f)
    (hw : w ∈ rightPlane) (hb : Tendsto b atTop (𝓝 w))
    (hy : Tendsto (fun n => rescale g (a n) (b n)) atTop (𝓝 y)) :
    f 1 = y := by
  -- BEGIN PROOF
  exact tendsto_nhds_unique (moving_cluster_limit h ha hf hw hb)
    (hy.comp hf.increasing.tendsto_atTop)
  -- END PROOF

end LeanLibrary.ExternalLimits
