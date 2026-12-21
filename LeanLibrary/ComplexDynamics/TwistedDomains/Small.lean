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

theorem disk_third {z : ℂ} (hz : ‖z‖ ≤ 1/10) : diskParam z ∈ ball (0 : ℂ) (1/3) := by
  -- BEGIN PROOF
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hhalf : ‖z / 2‖ ≤ 1 / 20 := by rw [norm_div, htwo]; linarith
  have htri := norm_sub_norm_le (1 : ℂ) (-(z / 2))
  rw [norm_one, norm_neg, sub_neg_eq_add] at htri
  have hlow : (19 : ℝ) / 20 ≤ ‖1 + z / 2‖ := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 20) hlow 2
  rw [mem_ball_zero_iff, diskParam, norm_div, norm_mul, norm_neg, htwo, norm_pow]
  apply (div_lt_iff₀ (pow_pos (by linarith) 2)).mpr
  linarith
  -- END PROOF

end LeanLibrary.TwistedDomains
