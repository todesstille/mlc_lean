module

public import LeanLibrary.ComplexDynamics.LiftIncrement.Defs

public section

namespace LeanLibrary.LiftIncrement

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
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor

theorem log_turn {a : ℂ} (ha : ‖a‖ ≤ 1/100) : Complex.log (turn a) = kappa * a := by
  -- BEGIN PROOF
  have hnorm : ‖kappa * a‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul kappa_size.2.1.le ha (norm_nonneg a) (by norm_num)).trans_lt (by norm_num)
  obtain ⟨hl, hu⟩ := abs_lt.mp ((Complex.abs_im_le_norm (kappa * a)).trans_lt hnorm)
  exact Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  -- END PROOF

end LeanLibrary.LiftIncrement
