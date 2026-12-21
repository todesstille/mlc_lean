module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem point_size {r : ℝ} (hr : SmallAngles r) {h : ℂ → ℂ} (hh : h ∈ baseClass)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) r) :
    ‖a‖ / 60 ≤ ‖fixedPt h a‖ ∧ ‖fixedPt h a‖ ≤ 60 * ‖a‖ := by
  -- BEGIN PROOF
  have hs := (size hh (hr.range ha)).2
  change ‖a‖ / 60 ≤ ‖sigma h (turn a)‖ ∧ ‖sigma h (turn a)‖ ≤ 60 * ‖a‖
  exact ⟨by linarith [hs.1, hr.lower a ha, norm_nonneg (sigma h (turn a))],
    by linarith [hs.2, hr.upper a ha]⟩
  -- END PROOF

end LeanLibrary.LogarithmicRotation
