module

public import LeanLibrary.ComplexDynamics.MarkedStraightening.Defs

public section

namespace LeanLibrary.MarkedStraightening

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
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity
open LeanLibrary.PositiveOrientation

theorem assemble_germ {c : ℂ} {H : ℂ → ℂ} {U : Set ℂ}
    (hc : c ∈ mandelbrotSet) (hd : Direct H) (hf : Continuous H)
    (ho : IsOpen U) (hu : filled c ⊆ U) (hm : ∀ w, H w ∈ filled c ↔ w ∈ filled c)
    (he : ∀ w ∈ U, H (quadraticMap c w) = quadraticMap c (H w)) :
    GermData c U H := by
  -- BEGIN PROOF
  refine ⟨ho, hu, hf.continuousOn, (hm 0).mpr (critical_filled hc), ?_, he, ?_⟩
  · intro w hw
    exact outside_iff.mpr (fun hm' ↦ (outside_iff.mp hw.2) ((hm w).mp hm'))
  · obtain ⟨A, ha, hA⟩ := hd
    exact ⟨A, ha.mono inter_subset_right, fun w hw ↦ hA w hw.2⟩
  -- END PROOF

end LeanLibrary.MarkedStraightening
