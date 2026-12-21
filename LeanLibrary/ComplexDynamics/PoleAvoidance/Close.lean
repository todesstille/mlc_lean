module

public import LeanLibrary.ComplexDynamics.PoleAvoidance.Defs

public section

namespace LeanLibrary.PoleAvoidance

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
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift

theorem factor_close {a w : ℂ} {δ : ℝ} (hd : 0 < δ) (ha : ‖a‖ ≤ δ/240)
    (hf : δ * ‖factor a w - 1‖ ≤ 60 * ‖a‖) : ‖factor a w - 1‖ < 1/2 := by
  -- BEGIN PROOF
  have hlt : δ * ‖factor a w - 1‖ < δ * (1 / 2) := by linarith
  exact (mul_lt_mul_iff_right₀ hd).mp hlt
  -- END PROOF

end LeanLibrary.PoleAvoidance
