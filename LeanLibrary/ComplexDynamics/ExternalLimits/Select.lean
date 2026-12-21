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

theorem shift_subsequence {b : ℕ → ℂ} (hb : containedShifts b) :
    ∃ w ∈ rightPlane, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (b ∘ s) atTop (𝓝 w) := by
  -- BEGIN PROOF
  obtain ⟨S, hS, hsub, he⟩ := hb
  obtain ⟨w, hw, s, hs, ht⟩ := hS.tendsto_subseq' he.frequently
  exact ⟨w, hsub hw, s, hs, ht⟩
  -- END PROOF

end LeanLibrary.ExternalLimits
