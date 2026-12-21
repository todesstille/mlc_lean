module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem analytic_beta {r : ℝ} {H : Family} (hv : Varies H turn (ball 0 r)) :
    AnalyticOnNhd ℂ (betaFamily H) (ball 0 r) := by
  -- BEGIN PROOF
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
  intro a ha
  have hm : mult H turn a ∈ Complex.slitPlane := second_slit (hv.base a ha) (hv.range ha)
  have han : AnalyticAt ℂ (mult H turn) a := mult_analytic hv a ha
  exact ((han.differentiableAt.clog hm).div_const kappa).differentiableWithinAt
  -- END PROOF

end LeanLibrary.LogarithmicRotation
