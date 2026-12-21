module

public import LeanLibrary.ComplexDynamics.DigitChart.Defs

public section

namespace LeanLibrary.DigitChart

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
open LeanLibrary.RotationInverse

theorem fraction_analytic {m v : ℂ} (hne : m-v ≠ 0) :
    AnalyticAt ℂ (fraction m) v ∧ HasDerivAt (fraction m) ((fraction m v)^2) v := by
  -- BEGIN PROOF
  have ha : AnalyticAt ℂ (fun z : ℂ => m - z) v :=
    (analyticAt_const (v := m)).sub analyticAt_id
  have hd : HasDerivAt (fun z : ℂ => m - z) (-1) v :=
    (hasDerivAt_id' v).const_sub m
  refine ⟨ha.inv hne, ?_⟩
  change HasDerivAt ((fun z : ℂ => m - z)⁻¹) (((m - v)⁻¹)^2) v
  simpa only [inv_pow, neg_neg, one_div] using hd.inv hne
  -- END PROOF

end LeanLibrary.DigitChart
