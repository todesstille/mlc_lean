module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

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

theorem recover_value {T : ℝ} {L j : ℂ → ℂ} (h : Doubling T j L) {z : ℂ} (hz : z ∈ collar T) :
    j z = z * Complex.exp (L z) := by
  -- BEGIN PROOF
  rw [h.ratio z hz, mul_comm z, div_mul_cancel₀ _ (show z ≠ 0 from hz.1.2)]
  -- END PROOF

end LeanLibrary.DoublingLog
