module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem depth_bounded {a : ℕ → ℂ} (ha : Approach a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, depth (a n) ≤ B := by
  -- BEGIN PROOF
  obtain ⟨B, hB⟩ := ha.limit.bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun n => (hB (mem_range_self n)).trans (le_max_left _ _)⟩
  -- END PROOF

end LeanLibrary.ExteriorRescaling
