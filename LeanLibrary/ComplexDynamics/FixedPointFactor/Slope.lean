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

theorem slope_at_source {v : ℂ → ℂ} {x : ℂ} {r : ℝ} (h : Controlled v r)
    (hx : x ∈ ball (0 : ℂ) r) :
    AnalyticOnNhd ℂ (dslope v x) (ball 0 r) := by
  -- BEGIN PROOF
  exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hx)).mpr
      (h.analytic.differentiableOn.mono ball_subset_closedBall))
  -- END PROOF

end LeanLibrary.FixedPointFactor
