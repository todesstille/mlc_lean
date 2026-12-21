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

theorem close_hole {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f (ball 0 r))
    (hb : ∀ a ∈ ball (0 : ℂ) r, a ≠ 0 → ‖f a‖ ≤ 1920) :
    ∀ a ∈ ball (0 : ℂ) r, ‖f a‖ ≤ 1920 := by
  -- BEGIN PROOF
  intro a hm
  by_cases hn : a = 0
  · subst a
    have hc := (ha 0 hm).continuousAt.norm
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) r :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    apply le_of_tendsto (x := 𝓝[≠] (0 : ℂ)) hc.continuousWithinAt
    filter_upwards [hball, hne] with z hz hz'
    exact hb z hz hz'
  · exact hb a hm hn
  -- END PROOF

end LeanLibrary.ParameterIncrement
