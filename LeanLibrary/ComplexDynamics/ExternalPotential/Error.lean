module

public import LeanLibrary.ComplexDynamics.ExternalPotential.Defs

public section

namespace LeanLibrary.ExternalPotential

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

theorem term_limit {g : ℂ → ℂ} {z : ℂ} (hl : Tendsto (fun n => g (squareIter n z)) atTop (𝓝 1)) :
    Tendsto (smallTerm g z) atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hn : Tendsto (fun n ↦ ‖g (squareIter n z)‖) atTop (𝓝 1) := by
    simpa only [norm_one] using hl.norm
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  unfold smallTerm
  simpa only [Real.log_one, mul_zero] using hp.mul (hn.log one_ne_zero)
  -- END PROOF

end LeanLibrary.ExternalPotential
