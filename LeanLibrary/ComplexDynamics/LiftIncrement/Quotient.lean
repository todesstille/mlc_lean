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

theorem quotient_size {s z u : ℂ} (hd : 1/2 ≤ ‖1 + z*u‖) (hu : ‖u‖ ≤ 16) :
    ‖(1 - s*u/(1+z*u)) - 1‖ ≤ 32 * ‖s‖ := by
  -- BEGIN PROOF
  have he : (1 - s * u / (1 + z * u)) - 1 = -(s * u / (1 + z * u)) := by ring
  rw [he, norm_neg, norm_div, norm_mul]
  apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hd)).mpr
  have hnum := mul_le_mul_of_nonneg_left hu (norm_nonneg s)
  have hden := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (norm_nonneg s))
  nlinarith
  -- END PROOF

end LeanLibrary.LiftIncrement
