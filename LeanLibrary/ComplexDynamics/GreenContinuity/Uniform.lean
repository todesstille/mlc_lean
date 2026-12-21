module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Defs

public section

namespace LeanLibrary.GreenContinuity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError

theorem height_local_error (p : ℂ × ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ q : ℂ × ℂ in 𝓝 p,
      |potential q.1 q.2 - heightApprox n q.1 q.2| < ε := by
  -- BEGIN PROOF
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹)^n * logCost p.1) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const (logCost p.1)
  have he' : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)⁻¹)^n * logCost p.1 < ε :=
    ht (gt_mem_nhds he)
  obtain ⟨n, hn⟩ := he'.exists
  have ha : Continuous (fun q : ℂ × ℂ => 2 + ‖q.1‖) :=
    continuous_const.add continuous_fst.norm
  have hc : Continuous (fun q : ℂ × ℂ => ((2 : ℝ)⁻¹)^n * logCost q.1) :=
    continuous_const.mul (ha.log fun _ => by positivity)
  have hb : ∀ᶠ q : ℂ × ℂ in 𝓝 p, ((2 : ℝ)⁻¹)^n * logCost q.1 < ε :=
    hc.continuousAt (gt_mem_nhds hn)
  exact ⟨n, hb.mono fun q hq => (height_error n q.1 q.2).trans_lt hq⟩
  -- END PROOF

end LeanLibrary.GreenContinuity
