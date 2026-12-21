module

public import LeanLibrary.ComplexDynamics.MovingFixedPoint.Defs

public section

namespace LeanLibrary.MovingFixedPoint

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier

theorem remove_collision {L x : ℂ → ℂ} {a : ℂ} (hl : AnalyticAt ℂ L a)
    (hz : ∀ᶠ t in 𝓝 a, L t = 1 → x t = 0)
    (hc : ContinuousAt x a)
    (ha : ∀ᶠ t in 𝓝 a, L t ≠ 1 → AnalyticAt ℂ x t) :
    AnalyticAt ℂ x a := by
  -- BEGIN PROOF
  rcases hl.eventually_eq_or_eventually_ne (analyticAt_const (v := (1 : ℂ))) with he | hne
  · apply (analyticAt_const (v := (0 : ℂ))).congr
    filter_upwards [he, hz] with t ht ht'
    exact (ht' ht).symm
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
    filter_upwards [hne, ha.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact (ht' ht).differentiableAt
  -- END PROOF

end LeanLibrary.MovingFixedPoint
