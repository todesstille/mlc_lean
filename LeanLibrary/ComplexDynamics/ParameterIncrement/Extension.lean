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

theorem continued_analytic {h : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (ha : AnalyticOnNhd ℂ (paramLog h z) (ball 0 r)) :
    AnalyticOnNhd ℂ (continued h z) (ball 0 r) := by
  -- BEGIN PROOF
  intro a ha'
  change AnalyticAt ℂ (fun t ↦ dslope (paramLog h z) 0 t / kappa) a
  simpa only [div_eq_mul_inv] using
    ((ha a ha').dslope 0).fun_mul (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ kappa⁻¹) a)
  -- END PROOF

end LeanLibrary.ParameterIncrement
