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

theorem logarithm_bound {m : ℂ} (hm : ‖m-1‖ < 1/2) (hk : 3 < ‖kappa‖) :
    ‖Complex.log m / kappa‖ ≤ ‖m-1‖ := by
  -- BEGIN PROOF
  have hd (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (1 / 2)) : HasDerivAt Complex.log z⁻¹ z := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - 1)).trans hz)).1
    simp only [sub_re, one_re] at hre
    exact Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  have hb (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) (1 / 2)) : ‖z⁻¹‖ ≤ 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have htri := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at htri
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  have hm' : m ∈ closedBall (1 : ℂ) (1 / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact hm.le
  have hbound := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hb (mem_closedBall_self (by norm_num)) hm'
  rw [Complex.log_one, sub_zero] at hbound
  rw [norm_div]
  refine (div_le_iff₀ (by linarith : 0 < ‖kappa‖)).mpr (hbound.trans ?_)
  rw [mul_comm ‖m - 1‖]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- END PROOF

end LeanLibrary.LogarithmicRotation
