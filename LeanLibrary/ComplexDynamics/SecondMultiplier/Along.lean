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

theorem quadratic_along {f g l : ℂ → ℂ} {a d : ℂ} {C : ℝ}
    (hc : 0 ≤ C) (hl : HasDerivAt l d a) (h0 : l a = 1)
    (he : ∀ᶠ z in 𝓝 a, ‖f z - g z‖ ≤ C * ‖l z-1‖^2) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 a, ‖f z - g z‖ ≤ B * ‖z-a‖^2 := by
  -- BEGIN PROOF
  obtain ⟨K, hK⟩ := hl.isBigO_sub.bound
  refine ⟨C * K ^ 2, ?_⟩
  filter_upwards [he, hK] with z hz hzK
  change ‖l z - l a‖ ≤ K * ‖z - a‖ at hzK
  rw [h0] at hzK
  calc
    ‖f z - g z‖ ≤ C * ‖l z - 1‖ ^ 2 := hz
    _ ≤ C * (K * ‖z - a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzK 2) hc
    _ = _ := by rw [mul_pow, mul_assoc]
  -- END PROOF

end LeanLibrary.SecondMultiplier
