module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem reciprocal_window {l : ℂ} (hn : l ≠ 0) (hb : 1/2 ≤ ‖l‖) (hu : ‖l‖ ≤ 2)
    (ht : ‖l-1‖ < radius/32) :
    l⁻¹ ∈ ball (1 : ℂ) (radius/2) ∧ ‖l-1‖ ≤ 2 * ‖l⁻¹-1‖ ∧ ‖l⁻¹-1‖ ≤ 2 * ‖l-1‖ := by
  -- BEGIN PROOF
  have hscale : ‖l‖ * ‖l⁻¹ - 1‖ = ‖l - 1‖ := by
    rw [← norm_mul, mul_sub, mul_inv_cancel₀ hn, mul_one, norm_sub_rev]
  have hlow := mul_le_mul_of_nonneg_right hb (norm_nonneg (l⁻¹ - 1))
  have hhigh := mul_le_mul_of_nonneg_right hu (norm_nonneg (l⁻¹ - 1))
  rw [hscale] at hlow hhigh
  refine ⟨?_, hhigh, by linarith⟩
  rw [mem_ball, dist_eq_norm]
  linarith [norm_nonneg (l - 1)]
  -- END PROOF

end LeanLibrary.FixedPointSplitting
