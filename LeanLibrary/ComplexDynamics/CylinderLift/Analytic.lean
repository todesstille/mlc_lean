module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

namespace LeanLibrary.CylinderLift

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

theorem lift_holomorphic {h : ℂ → ℂ} {a : ℂ} (hi : Input h a) :
    AnalyticOnNhd ℂ (liftMap h a) (liftDomain h a) := by
  -- BEGIN PROOF
  intro w hw
  have ht := tau_analytic a (fixedPt h a) w hw.1
  have hd := (increment_analytic hi _ hw.2).comp_of_eq ht rfl
  exact analyticAt_id.fun_add hd
  -- END PROOF

end LeanLibrary.CylinderLift
