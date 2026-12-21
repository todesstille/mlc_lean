module

public import LeanLibrary.ComplexDynamics.ExteriorCluster.Defs

public section

namespace LeanLibrary.ExteriorCluster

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

theorem moving_argument {g f : ℂ → ℂ} {a b : ℕ → ℂ} {s : ℕ → ℕ} {w : ℂ} (h : Cluster g a s f)
    (hw : w ∈ rightPlane) (ho : IsOpen rightPlane) (hb : Tendsto b atTop (𝓝 w)) :
    Tendsto (fun n => rescale g (a (s n)) (b (s n))) atTop (𝓝 (f w)) := by
  -- BEGIN PROOF
  apply h.limit.tendsto_comp (h.analytic w hw).continuousAt.continuousWithinAt hw
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hw)]
  exact hb.comp h.increasing.tendsto_atTop
  -- END PROOF

end LeanLibrary.ExteriorCluster
