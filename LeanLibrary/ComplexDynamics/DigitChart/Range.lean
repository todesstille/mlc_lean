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

theorem chart_range {r : ℝ} {b g : ℂ → ℂ} (h : Branch b g r) {m v : ℂ}
    (hy : fraction m v ∈ ball (0 : ℂ) (targetR r)) :
    digit g m v ∈ ball (0 : ℂ) (r/2) := by
  -- BEGIN PROOF
  have hs := h.small (fraction m v) hy
  have ht := mem_ball_zero_iff.mp hy
  unfold targetR scaleR at ht
  rw [mem_ball_zero_iff, digit]
  linarith [h.pos]
  -- END PROOF

end LeanLibrary.DigitChart
