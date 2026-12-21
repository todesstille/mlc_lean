module

public import LeanLibrary.ComplexDynamics.SecondMultiplier.Defs

public section

namespace LeanLibrary.SecondMultiplier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting

theorem endpoint_oscillation {h : ℂ → ℂ} (hh : h ∈ baseClass) {x z : ℂ} (hx : ‖x‖ ≤ 1/4)
    (hz : z ∈ closedBall (0 : ℂ) ‖x‖) :
    ‖deriv (slopeMap h) z - deriv (slopeMap h) x‖ ≤ 400000 * ‖x‖ := by
  -- BEGIN PROOF
  have hz' := mem_closedBall_zero_iff.mp hz
  have hd := derivative_variation hh (mem_closedBall_zero_iff.mpr hx)
    (mem_closedBall_zero_iff.mpr (hz'.trans hx))
  linarith [norm_sub_le z x]
  -- END PROOF

end LeanLibrary.SecondMultiplier
