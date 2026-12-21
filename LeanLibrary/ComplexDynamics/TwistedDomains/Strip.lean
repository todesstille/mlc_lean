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

theorem turn_strip {a : ℂ} (ha : a ∈ strip) :
    0 < stretch ∧ turn a ≠ 0 ∧ 1 ≤ stretch * ‖turn a‖ ∧ ‖turn a‖ ≤ stretch := by
  -- BEGIN PROOF
  have hnorm : ‖turn a‖ = Real.exp (-(2 * Real.pi) * a.im) := by
    rw [turn, Complex.norm_exp, kappa]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  obtain ⟨hl, hu⟩ := abs_le.mp (show |a.im| ≤ Real.sqrt 2 / 2 from ha)
  have hlo := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
  have hhi := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  refine ⟨Real.exp_pos _, Complex.exp_ne_zero _, ?_, ?_⟩
  · rw [stretch, hnorm, ← Real.exp_add, Real.one_le_exp_iff]
    linarith
  · rw [stretch, hnorm, Real.exp_le_exp]
    linarith
  -- END PROOF

end LeanLibrary.TwistedDomains
