module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Defs

public section

namespace LeanLibrary.QuadraticRigidity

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

theorem boundary_approach {c x : ℂ} (hx : x ∈ juliaBoundary c) :
    x ∈ filled c ∧ ∃ b : ℕ → ℂ, (∀ n, b n ∈ outside c) ∧ Tendsto b atTop (𝓝 x) := by
  -- BEGIN PROOF
  rw [juliaBoundary, frontier_eq_closure_inter_closure, (filled_compact c).isClosed.closure_eq] at hx
  obtain ⟨b, hb, hl⟩ := mem_closure_iff_seq_limit.mp hx.2
  exact ⟨hx.1, b, fun n => outside_iff.mpr (hb n), hl⟩
  -- END PROOF

end LeanLibrary.QuadraticRigidity
