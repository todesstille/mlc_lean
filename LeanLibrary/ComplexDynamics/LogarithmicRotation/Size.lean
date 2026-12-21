module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem turn_comparison (hk : 3 < ‖kappa‖ ∧ ‖kappa‖ < 9) (h0 : turn 0 = 1) (hd : HasDerivAt turn kappa 0) :
    ∀ᶠ a in 𝓝 (0 : ℂ), ‖a‖ ≤ ‖turn a - 1‖ ∧ ‖turn a - 1‖ ≤ 10 * ‖a‖ := by
  -- BEGIN PROOF
  have hc := (continuousAt_dslope_same.mpr hd.differentiableAt).norm.tendsto
  rw [dslope_same, hd.deriv] at hc
  have hlo : (1 : ℝ) < ‖kappa‖ := by linarith [hk.1]
  have hup : ‖kappa‖ < (10 : ℝ) := by linarith [hk.2]
  filter_upwards [tendsto_const_nhds.eventually_lt hc hlo,
    hc.eventually_lt tendsto_const_nhds hup] with a ha hb
  have he : ‖a‖ * ‖dslope turn 0 a‖ = ‖turn a - 1‖ := by
    simpa only [smul_eq_mul, norm_mul, sub_zero, h0] using
      congrArg norm (sub_smul_dslope turn 0 a)
  rw [← he]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.le (norm_nonneg a),
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb.le (norm_nonneg a)⟩
  -- END PROOF

end LeanLibrary.LogarithmicRotation
