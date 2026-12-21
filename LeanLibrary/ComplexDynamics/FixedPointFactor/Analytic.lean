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

theorem factor_analytic {h : ℂ → ℂ} {l : ℂ}
    (hd : AnalyticOnNhd ℂ (dslope (slopeMap h) (source h l)) (ball 0 radius))
    (hm : ∀ z ∈ localDisk, l*z ∈ ball (0 : ℂ) radius) :
    AnalyticOnNhd ℂ (cofactor h l) localDisk := by
  -- BEGIN PROOF
  intro z hz
  have ha : AnalyticAt ℂ (fun w : ℂ => l*w) z := analyticAt_const.fun_mul analyticAt_id
  have hc := (hd _ (hm z hz)).comp_of_eq ha rfl
  exact analyticAt_const.fun_mul hc
  -- END PROOF

end LeanLibrary.FixedPointFactor
