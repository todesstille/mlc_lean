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

theorem exp_increment {h : ℂ → ℂ} {a z : ℂ} (ha : a ≠ 0) (hn : quotient h a z ≠ 0) :
    Complex.exp (kappa * a * increment h a z) = quotient h a z := by
  -- BEGIN PROOF
  rw [increment, mul_div_left_comm, div_self (mul_ne_zero kappa_size.2.2 ha), mul_one]
  exact Complex.exp_log hn
  -- END PROOF

end LeanLibrary.LiftIncrement
