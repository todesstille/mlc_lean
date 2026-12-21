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

theorem cluster_exists {g : ℂ → ℂ} {c : ℂ} {a : ℕ → ℂ} (h : ExternalSeries c g) (ha : Approach a)
    (ho : IsOpen rightPlane) : ∃ s f, Cluster g a s f := by
  -- BEGIN PROOF
  obtain ⟨s, f, hs, hf, hl⟩ := TauCeti.montel ho
    (fun n => (rescale_regular h (ha.domain n)).differentiableOn) (rescale_family h ha)
  exact ⟨s, f, hs, (Complex.analyticOnNhd_iff_differentiableOn ho).mpr hf, hl⟩
  -- END PROOF

end LeanLibrary.ExteriorCluster
