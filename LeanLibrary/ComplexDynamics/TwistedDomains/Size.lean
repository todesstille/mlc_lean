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

theorem critical_size {φ : ℂ → ℂ} (h : IsNormalizer φ) {x : ℂ}
    (hl : 1/5 ≤ ‖x‖) (hu : ‖x‖ ≤ 1/4) (hx : diskParam x = sourcePoint) :
    4/27 ≤ ‖criticalPoint φ‖ ∧ ‖criticalPoint φ‖ ≤ 4/3 := by
  -- BEGIN PROOF
  have hb : x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨hl', hu'⟩ := norm_bounds_of_isSchlicht (normal_schlicht h) hb
  have hn : ‖normalized φ x‖ = (1/2 : ℝ) * ‖criticalPoint φ‖ := by
    rw [normalized, hx, criticalPoint, norm_mul]
    norm_num
  rw [hn] at hl' hu'
  have hcp := norm_nonneg (criticalPoint φ)
  have hdlo : (1 + ‖x‖)^2 ≤ (5/4 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hdhi : (3/4 : ℝ)^2 ≤ (1 - ‖x‖)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hlo := (div_le_iff₀ (by positivity : 0 < (1 + ‖x‖)^2)).mp hl'
  have hup := (le_div_iff₀ (by positivity : 0 < (1 - ‖x‖)^2)).mp hu'
  constructor
  · have hh := mul_le_mul_of_nonneg_left hdlo (by positivity : 0 ≤ (1/2 : ℝ) * ‖criticalPoint φ‖)
    linarith
  · have hh := mul_le_mul_of_nonneg_left hdhi (by positivity : 0 ≤ (1/2 : ℝ) * ‖criticalPoint φ‖)
    linarith
  -- END PROOF

end LeanLibrary.TwistedDomains
