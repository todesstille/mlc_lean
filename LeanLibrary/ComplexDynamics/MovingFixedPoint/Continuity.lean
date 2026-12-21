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

theorem continuous_collision {H : Family} {L : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Varies H L U) (ha : a ∈ U)
    (hl : L a = 1) (hz : point H L a = 0) : ContinuousAt (point H L) a := by
  -- BEGIN PROOF
  have hc : ContinuousAt (fun t => (6 : ℝ) * ‖L t - 1‖) a :=
    continuousAt_const.mul (((h.parameter a ha).continuousAt.sub continuousAt_const).norm)
  have ht : Tendsto (fun t => (6 : ℝ) * ‖L t - 1‖) (𝓝 a) (𝓝 0) := by
    simpa only [hl, sub_self, norm_zero, mul_zero] using hc.tendsto
  rw [ContinuousAt, hz]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.domain.mem_nhds ha] with t ht
  exact (size (h.base t ht) (h.range ht)).2.2
  -- END PROOF

end LeanLibrary.MovingFixedPoint
