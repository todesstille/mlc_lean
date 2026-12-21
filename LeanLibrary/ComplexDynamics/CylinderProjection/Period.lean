module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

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

theorem factor_eq {a v w : ℂ} (ha : a ≠ 0) :
    factor a v = factor a w ↔ ∃ n : ℤ, v = w + n/a := by
  -- BEGIN PROOF
  have hk := kappa_size.2.2
  unfold factor
  rw [Complex.exp_eq_exp_iff_exists_int]
  change (∃ n : ℤ, -kappa * a * v = -kappa * a * w + n * kappa) ↔ _
  have hperiod (n : ℤ) :
      -kappa * a * (w + (n : ℂ) / a) = -kappa * a * w - n * kappa := by
    field_simp [ha]
    ring
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hk) ha) ?_⟩
    rw [hn, hperiod, Int.cast_neg]
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    rw [hperiod, Int.cast_neg]
    ring
  -- END PROOF

end LeanLibrary.CylinderProjection
