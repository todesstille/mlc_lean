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

theorem rescale_to_boundary {g : ℂ → ℂ} {c w : ℂ} {a : ℕ → ℂ} (h : ExternalSeries c g) (ha : Approach a)
    (hw : w ∈ rightPlane) :
    (∀ n, rescale g (a n) w ∈ outside c) ∧
    Tendsto (fun n => potential c (rescale g (a n) w)) atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hp (n : ℕ) := rescale_potential h (arg_properties (ha.domain n) hw).1
    (arg_properties (ha.domain n) hw).2
  refine ⟨fun n => (hp n).1, ?_⟩
  simp only [funext fun n => (hp n).2]
  simpa only [zero_mul] using ha.limit.mul_const w.re
  -- END PROOF

end LeanLibrary.ExteriorCluster
