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

theorem increment_holomorphic {h : ℂ → ℂ} {a : ℂ} (hi : Input h a)
    (hn : ∀ z ∈ localDisk, 1 + z * cofactor h (turn a) z ≠ 0)
    (hq : ∀ z ∈ localDisk, quotient h a z ∈ Complex.slitPlane) :
    AnalyticOnNhd ℂ (increment h a) localDisk := by
  -- BEGIN PROOF
  apply (Complex.analyticOnNhd_iff_differentiableOn (s := localDisk) isOpen_ball).mpr
  intro z hz
  have hc := (factor_data hi.base hi.window_mem).analytic z hz
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
  have hnum := (analyticAt_const (v := fixedPt h a)).mul hc
  have hden := hone.add (analyticAt_id.mul hc)
  have hquot : AnalyticAt ℂ (quotient h a) z :=
    hone.sub (hnum.div hden (hn z hz))
  exact (((hquot.differentiableAt.clog (hq z hz)).div_const (kappa * a)).differentiableWithinAt)
  -- END PROOF

end LeanLibrary.LiftIncrement
