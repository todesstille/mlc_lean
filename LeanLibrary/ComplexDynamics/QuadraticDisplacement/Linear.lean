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

theorem quadratic_slope : slopeMap Qzero = fun z : ℂ => 1 + (27/16)*z := by
  -- BEGIN PROOF
  funext z
  unfold slopeMap
  by_cases hz : z = 0
  · subst z
    rw [dslope_same, quadratic_base.tangent]
    simp
  · rw [dslope_of_ne _ hz, slope_def_field, quadratic_base.zero, sub_zero, sub_zero, Qzero]
    apply (div_eq_iff hz).mpr
    ring
  -- END PROOF

end LeanLibrary.QuadraticDisplacement
