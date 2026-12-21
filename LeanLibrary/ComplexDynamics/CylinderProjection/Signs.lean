module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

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

theorem end_signs (a w : ℂ) :
    (0 < (a*w).im → 1 < endScale a w) ∧ ((a*w).im < 0 → endScale a w < 1) := by
  -- BEGIN PROOF
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold endScale
  rw [← Real.exp_zero, Real.exp_lt_exp, Real.exp_lt_exp]
  exact ⟨fun h => mul_pos hp h, fun h => mul_neg_of_pos_of_neg hp h⟩
  -- END PROOF

end LeanLibrary.CylinderProjection
