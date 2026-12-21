module

public import LeanLibrary.ComplexDynamics.FixedPointFactor.Defs

public section

namespace LeanLibrary.FixedPointFactor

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

theorem twist_holomorphic {h : ℂ → ℂ} {l : ℂ} (hf : FactorData h l) :
    AnalyticOnNhd ℂ (twist h l) localDisk := by
  -- BEGIN PROOF
  rw [funext hf.identity]
  intro z hz
  have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  exact hi.fun_add ((hi.fun_mul (hi.fun_sub analyticAt_const)).fun_mul (hf.analytic z hz))
  -- END PROOF

end LeanLibrary.FixedPointFactor
