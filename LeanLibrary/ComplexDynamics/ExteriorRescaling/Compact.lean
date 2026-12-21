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

theorem compact_real_bound {S : Set ℂ} (hs : IsCompact S) :
    ∃ M : ℝ, ∀ w ∈ S, w.re ≤ M := by
  -- BEGIN PROOF
  obtain ⟨M, hM⟩ := (hs.image Complex.continuous_re).bddAbove
  exact ⟨M, fun _ hw => hM (mem_image_of_mem Complex.re hw)⟩
  -- END PROOF

end LeanLibrary.ExteriorRescaling
