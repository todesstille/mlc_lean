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

theorem increment_zero {h : ℂ → ℂ} {a : ℂ} (hi : Input h a)
    (ht : Complex.log (turn a) = kappa * a) : increment h a 0 = 1 := by
  -- BEGIN PROOF
  have ho : quotient h a 0 = turn a := by
    simpa only [quotient, zero_mul, add_zero, div_one, fixedPt] using
      (factor_data hi.base hi.window_mem).origin
  rw [increment, ho, ht, div_self (mul_ne_zero kappa_size.2.2 hi.nonzero)]
  -- END PROOF

end LeanLibrary.LiftIncrement
