module

public import LeanLibrary.ComplexDynamics.ParabolicInfinity.Defs

public section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem origin_variation {h : ℂ → ℂ} (hh : h ∈ baseClass) {z u : ℂ} (hz : ‖z‖ ≤ radius)
    (hu : u ∈ closedBall (0 : ℂ) ‖z‖) : ‖deriv (slopeMap h) u - coeff h‖ ≤ 200000 * ‖z‖ := by
  -- BEGIN PROOF
  have hu' := mem_closedBall_zero_iff.mp hu
  have hrad : radius ≤ 1/4 := by norm_num [radius]
  have hb := derivative_variation hh (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1/4))
    (mem_closedBall_zero_iff.mpr (hu'.trans (hz.trans hrad)))
  rw [sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hu' (by norm_num))
  -- END PROOF

end LeanLibrary.ParabolicInfinity
