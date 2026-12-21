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

theorem boundary_of_sequence {c x : ℂ} {b : ℕ → ℂ} (ho : ∀ n, b n ∈ outside c)
    (hx : Tendsto b atTop (𝓝 x)) (ht : Tendsto (fun n => potential c (b n)) atTop (𝓝 0)) :
    x ∈ juliaBoundary c := by
  -- BEGIN PROOF
  have hp := (continuous_potential c).continuousAt.tendsto.comp hx
  have he := tendsto_nhds_unique hp ht
  have hf : x ∈ filled c := potential_zero.mp he
  apply (mem_frontier_iff_notMem_interior hf).mpr
  intro hi
  have hb : ∀ᶠ n in atTop, b n ∈ interior (filled c) := hx (isOpen_interior.mem_nhds hi)
  obtain ⟨n, hn⟩ := hb.exists
  exact outside_iff.mp (ho n) (interior_subset hn)
  -- END PROOF

end LeanLibrary.ExteriorCluster
