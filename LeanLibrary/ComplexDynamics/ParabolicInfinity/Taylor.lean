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

theorem slope_remainder {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : ‖z‖ ≤ radius)
    (hd : ∀ u ∈ closedBall (0 : ℂ) ‖z‖, ‖deriv (slopeMap h) u - coeff h‖ ≤ 200000 * ‖z‖) :
    ‖slopeMap h z - 1 - coeff h * z‖ ≤ 200000 * ‖z‖^2 := by
  -- BEGIN PROOF
  let g : ℂ → ℂ := fun u ↦ slopeMap h u - coeff h * u
  have ha := slope_analytic (base_data hh)
  have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ ball 0 (1 / 2) :=
    closedBall_subset_ball (hz.trans_lt (by norm_num [radius]))
  have hderiv (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) ‖z‖) :
      HasDerivAt g (deriv (slopeMap h) u - coeff h) u := by
    have hm : HasDerivAt (fun v : ℂ ↦ coeff h * v) (coeff h) u := hasDerivAt_const_mul _
    exact (ha.1 u (hsub hu)).differentiableAt.hasDerivAt.fun_sub hm
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_self (norm_nonneg _)
  have hz' : z ∈ closedBall (0 : ℂ) ‖z‖ := by simp
  have hbound := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hderiv u hu).differentiableAt)
    (fun u hu ↦ (hderiv u hu).deriv.symm ▸ hd u hu) hzero hz'
  simpa only [g, ha.2, mul_zero, sub_zero, sub_right_comm (slopeMap h z), pow_two, mul_assoc]
    using hbound
  -- END PROOF

end LeanLibrary.ParabolicInfinity
