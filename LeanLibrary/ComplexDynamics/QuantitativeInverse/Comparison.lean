module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Defs

public section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

theorem compare_secant {a d u : ℂ} (hl : 1 ≤ ‖a‖) (hu : ‖a‖ ≤ 7/2)
    (he : ‖u - a*d‖ ≤ 1/4 * ‖d‖) :
    3/4 * ‖d‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 4 * ‖d‖ := by
  -- BEGIN PROOF
  have hleft := (norm_sub_norm_le (a * d) u).trans (by simpa only [norm_sub_rev] using he)
  have hright := (norm_sub_norm_le u (a * d)).trans he
  rw [norm_mul] at hleft hright
  have hlow := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
  have hupp := mul_le_mul_of_nonneg_right hu (norm_nonneg d)
  constructor
  · linarith
  · linarith [norm_nonneg d]
  -- END PROOF

end LeanLibrary.QuantitativeInverse
