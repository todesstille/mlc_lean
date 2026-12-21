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

theorem moving_log {h : ℂ → ℂ} {z a : ℂ} (hs : AnalyticAt ℂ (fixedPt h) a)
    (hu : AnalyticAt ℂ (fun t => cofactor h (turn t) z) a)
    (hd : 1 + z * cofactor h (turn a) z ≠ 0) (hl : quotient h a z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (paramLog h z) a := by
  -- BEGIN PROOF
  have hden := (analyticAt_const (v := (1 : ℂ))).fun_add
    ((analyticAt_const (v := z)).fun_mul hu)
  have hq : AnalyticAt ℂ (fun t => quotient h t z) a :=
    analyticAt_const.fun_sub ((hs.fun_mul hu).fun_div hden hd)
  have hlog : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    (Complex.analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
      (fun _ hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
  exact (hlog _ hl).comp_of_eq hq rfl
  -- END PROOF

end LeanLibrary.ParameterIncrement
