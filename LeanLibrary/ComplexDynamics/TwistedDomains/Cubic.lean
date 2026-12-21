module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Defs

public section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem cubic_injective : InjOn model (ball (0 : ℂ) (1/3)) := by
  -- BEGIN PROOF
  intro z hz w hw he
  have hz' := mem_ball_zero_iff.mp hz
  have hw' := mem_ball_zero_iff.mp hw
  have ht := norm_sub_norm_le (1 : ℂ) (-(z+w))
  rw [norm_one, norm_neg, sub_neg_eq_add, ← add_assoc] at ht
  have hlo : (1/3 : ℝ) < ‖1+z+w‖ := by linarith [norm_add_le z w]
  have hup : ‖z*w‖ < (1/3 : ℝ)^2 := by
    rw [norm_mul, pow_two]
    calc
      ‖z‖ * ‖w‖ ≤ (1/3 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hz'.le (norm_nonneg w)
      _ < (1/3 : ℝ) * (1/3 : ℝ) := mul_lt_mul_of_pos_left hw' (by norm_num)
  have hn : (1+z+w)^2 - z*w ≠ 0 := by
    intro heq
    have hn' := congrArg norm (sub_eq_zero.mp heq)
    rw [norm_pow] at hn'
    nlinarith [mul_pos (sub_pos.mpr hlo) (by positivity : 0 < ‖1+z+w‖ + 1/3)]
  have hp : (z-w) * ((1+z+w)^2 - z*w) = 0 := by
    calc
      _ = model z - model w := by unfold model; ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)
  -- END PROOF

end LeanLibrary.TwistedDomains
