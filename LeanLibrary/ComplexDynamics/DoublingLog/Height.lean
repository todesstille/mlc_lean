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

theorem depth_ratio {T : ℝ} {L j : ℂ → ℂ} (h : Doubling T j L) {z : ℂ} (hz : z ∈ collar T) :
    depth (j z) = depth z - (L z).re := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := fun he ↦ hz.1.2 (mem_singleton_iff.mpr he)
  have he : j z = z * Complex.exp (L z) := by
    rw [h.ratio z hz, mul_comm, div_mul_cancel₀ _ hn]
  rw [depth, he, norm_mul, Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr hn) (Real.exp_ne_zero _), Real.log_exp, depth]
  ring
  -- END PROOF

end LeanLibrary.DoublingLog
