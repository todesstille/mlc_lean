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

theorem secant_slope {v : ℂ → ℂ} {x y : ℂ} {r : ℝ} (h : Controlled v r)
    (hx : x ∈ ball (0 : ℂ) r) (hy : y ∈ ball (0 : ℂ) r) :
    3/4 ≤ ‖dslope v x y‖ ∧ ‖dslope v x y‖ ≤ 4 := by
  -- BEGIN PROOF
  have hx' := ball_subset_closedBall hx
  have hy' := ball_subset_closedBall hy
  by_cases he : y = x
  · subst y
    rw [dslope_same]
    exact deriv_separation h hx'
  · obtain ⟨hl, hu⟩ := secant_bounds h x hx' y hy'
    have hm : ‖y-x‖ * ‖dslope v x y‖ = ‖v y - v x‖ := by
      simpa only [smul_eq_mul, norm_mul] using congrArg norm (sub_smul_dslope v x y)
    rw [← hm] at hl hu
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    exact ⟨le_of_mul_le_mul_left (by simpa only [mul_comm] using hl) hp,
      le_of_mul_le_mul_left (by simpa only [mul_comm] using hu) hp⟩
  -- END PROOF

end LeanLibrary.FixedPointFactor
