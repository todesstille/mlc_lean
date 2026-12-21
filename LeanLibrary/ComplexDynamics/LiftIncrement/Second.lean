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

theorem increment_second {h : ℂ → ℂ} {a : ℂ} (hi : Input h a)
    (hm : Complex.log (second h (turn a))⁻¹ = -Complex.log (second h (turn a))) :
    increment h a (fixedPt h a) = -beta h a / a := by
  -- BEGIN PROOF
  have ht := (factor_data hi.base hi.window_mem).target
  have hn : second h (turn a) ≠ 0 := Complex.slitPlane_ne_zero (second_slit hi.base hi.window_mem)
  have hp : sigma h (turn a) * cofactor h (turn a) (sigma h (turn a)) = second h (turn a) - 1 := by
    linear_combination ht
  have hq : quotient h a (fixedPt h a) = (second h (turn a))⁻¹ := by
    rw [quotient, fixedPt, ht, hp, sub_div, div_self hn, sub_sub_cancel, one_div]
  rw [increment, hq, hm, beta, neg_div, neg_div, div_div]
  -- END PROOF

end LeanLibrary.LiftIncrement
