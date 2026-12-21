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

theorem transit_bound {h : ℂ → ℂ} (hh : h ∈ baseClass) (w : ℂ) : ‖transit h w‖ ≤ ‖w‖⁻¹ := by
  -- BEGIN PROOF
  have hc : 1 ≤ ‖coeff h‖ := (coefficient_bounds hh).1
  have hp : 0 < ‖coeff h‖ := zero_lt_one.trans_le hc
  rw [transit, invertAt, norm_neg, norm_inv, norm_mul, mul_inv]
  calc
    ‖(coeff h)‖⁻¹ * ‖w‖⁻¹ ≤ 1 * ‖w‖⁻¹ :=
      mul_le_mul_of_nonneg_right ((inv_le_one₀ hp).mpr hc) (by positivity)
    _ = ‖w‖⁻¹ := one_mul _
  -- END PROOF

end LeanLibrary.ParabolicInfinity
