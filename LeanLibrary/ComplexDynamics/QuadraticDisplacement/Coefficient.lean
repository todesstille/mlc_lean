module

public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Defs

public section

namespace LeanLibrary.QuadraticDisplacement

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
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds

theorem quadratic_cofactor (hl : slopeMap Qzero = fun z : ℂ => 1 + (27/16)*z)
    (hs : ∀ u v : ℂ, dslope (fun z : ℂ => 1 + (27/16)*z) u v = 27/16)
    (a : ℂ) :
    (∀ z, cofactor Qzero (turn a) z = (turn a)^2 * (27/16)) ∧ (turn a)^2 * (27/16) ≠ 0 := by
  -- BEGIN PROOF
  constructor
  · intro z
    rw [cofactor, hl, hs]
  · have hn : turn a ≠ 0 := Complex.exp_ne_zero _
    exact mul_ne_zero (pow_ne_zero _ hn) (by norm_num)
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
