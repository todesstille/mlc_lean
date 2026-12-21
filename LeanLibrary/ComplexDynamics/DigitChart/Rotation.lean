module

public import LeanLibrary.ComplexDynamics.DigitChart.Defs

public section

namespace LeanLibrary.DigitChart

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
open LeanLibrary.RotationInverse

theorem chart_rotation {r : ℝ} {b g : ℂ → ℂ} (h : Branch b g r) {m v : ℂ}
    (hy : fraction m v ∈ ball (0 : ℂ) (targetR r)) : -(b (digit g m v))⁻¹ = v - m := by
  -- BEGIN PROOF
  rw [digit, h.right hy, fraction, inv_inv, neg_sub]
  -- END PROOF

end LeanLibrary.DigitChart
