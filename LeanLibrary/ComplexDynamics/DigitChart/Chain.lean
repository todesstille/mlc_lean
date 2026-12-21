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

theorem chart_deriv {r : ℝ} {b g : ℂ → ℂ} (h : Branch b g r) {m v : ℂ}
    (ha : fraction m v ∈ ball (0 : ℂ) (targetR r))
    (hf : HasDerivAt (fraction m) ((fraction m v)^2) v) :
    deriv (digit g m) v = deriv g (fraction m v) * (fraction m v)^2 := by
  -- BEGIN PROOF
  exact (((h.analytic _ ha).differentiableAt.hasDerivAt).comp v hf).deriv
  -- END PROOF

end LeanLibrary.DigitChart
