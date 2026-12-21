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

theorem quadratic_injective : InjOn Qzero (ball (0 : ℂ) (8/27)) := by
  -- BEGIN PROOF
  intro z hz w hw hzw
  have hsum : ‖z + w‖ < 16 / 27 := by
    linarith [norm_add_le z w, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw]
  have hcoef : ‖(27 / 16 : ℂ)‖ = 27 / 16 := by norm_num [norm_div]
  have hsmall : ‖(27 / 16 : ℂ) * (z + w)‖ < 1 := by
    rw [norm_mul, hcoef]
    linarith
  have hne : 1 + (27 / 16 : ℂ) * (z + w) ≠ 0 := by
    intro he
    have he' : (27 / 16 : ℂ) * (z + w) = -1 := by linear_combination he
    rw [he', norm_neg, norm_one] at hsmall
    exact (lt_irrefl _) hsmall
  have hfactor : (z - w) * (1 + (27 / 16 : ℂ) * (z + w)) = Qzero z - Qzero w := by
    unfold Qzero
    ring
  have hzero := hfactor.trans (sub_eq_zero.mpr hzw)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)
  -- END PROOF

end LeanLibrary.TwistedDomains
