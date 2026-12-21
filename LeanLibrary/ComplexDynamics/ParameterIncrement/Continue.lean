module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Defs

public section

namespace LeanLibrary.ParameterIncrement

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

theorem continued_eq {h : ℂ → ℂ} {z a : ℂ} (h0 : paramLog h z 0 = 0) (ha : a ≠ 0) :
    continued h z a = increment h a z := by
  -- BEGIN PROOF
  rw [continued, dslope_of_ne _ ha, slope_def_field, sub_zero, h0, sub_zero,
    div_div, mul_comm a kappa]
  rfl
  -- END PROOF

end LeanLibrary.ParameterIncrement
