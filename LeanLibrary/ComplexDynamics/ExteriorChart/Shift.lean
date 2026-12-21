module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Inverse

/-! Uniform estimates on the change of variables, with a fixed translation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- The translation at infinity is independent of z. -/
def shift (φ : ℂ → ℂ) := (0.18:ℂ) + 1.14 * tail (normal φ) 0

theorem shift_bound (hφ : IsNormalizer φ) : ‖shift φ - 0.18‖ ≤ 2.28 := by
  rw [shift, add_sub_cancel_left, norm_mul]
  have h := tail_at_origin (normal_schlicht hφ)
  norm_num
  linarith

theorem source_identity (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) :
    z - source φ z - shift φ =
      1.14 * (tail (normal φ) (pre φ z) - tail (normal φ) 0) - 0.1 * pre φ z := by
  obtain ⟨_,he,hn⟩ := pre_basic hφ hz
  rw [tail_eq (normal_schlicht hφ) hn, he, inv_div, source, J, shift]
  ring

theorem source_error (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖)
    (hr : 0 < r) (hr' : r^2 ≤ 1/2) (ht : ‖pre φ z‖ ≤ r) :
    ‖z - source φ z - shift φ‖ ≤ 1.14 * (r / (1-r^2)^2) + 0.1 * r := by
  rw [source_identity hφ hz]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  norm_num
  have hh := tail_variation (normal_schlicht hφ) hr hr' ht
  gcongr
  exact hh.trans (by gcongr)

theorem source_near (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) :
    ‖z - source φ z - shift φ‖ ≤ 0.147 := by
  have hh := source_error hφ hz (by norm_num) (by norm_num) (pre_small hφ hz)
  exact hh.trans (by norm_num)

theorem source_far (hφ : IsNormalizer φ) (hz : 23.38 ≤ ‖z‖) :
    ‖z - source φ z - shift φ‖ ≤ 0.069 := by
  have hh := source_error hφ (by linarith) (by norm_num) (by norm_num) (pre_deep hφ hz)
  exact hh.trans (by norm_num)

theorem projected_loss {e : ℂ} {b : ℝ} (hφ : IsNormalizer φ)
    (hu : ‖e‖ = 1) (he : e.re ≤ 0.867) (hb : ‖z - source φ z - shift φ‖ ≤ b) :
    (z * conj e).re - (source φ z * conj e).re ≤ 2.437 + b := by
  have h := (re_le_norm ((z - source φ z - shift φ) * conj e))
  have k := (re_le_norm ((shift φ - 0.18) * conj e))
  rw [norm_mul, norm_conj, hu, mul_one, sub_mul, sub_mul, sub_re, sub_re] at h
  rw [norm_mul, norm_conj, hu, mul_one, sub_mul, sub_re,
    show ((0.18:ℂ) * conj e).re = 0.18 * e.re by norm_num] at k
  linarith [shift_bound hφ]

theorem proj_norm (e : ℂ) (hu : ‖e‖ = 1) (z : ℂ) : (z * conj e).re ≤ ‖z‖ := by
  simpa only [norm_mul, norm_conj, hu, mul_one] using re_le_norm (z * conj e)

theorem half_near {e : ℂ} (hφ : IsNormalizer φ) (hu : ‖e‖ = 1) (he : e.re ≤ 0.867)
    (hz : 12.5 ≤ (z * conj e).re) : 9.91 < (source φ z * conj e).re := by
  have h := projected_loss hφ hu he (source_near hφ (hz.trans (proj_norm e hu z)))
  linarith

theorem half_far {e : ℂ} (hφ : IsNormalizer φ) (hu : ‖e‖ = 1) (he : e.re ≤ 0.867)
    (hz : 23.38 ≤ (z * conj e).re) : 20.87 < (source φ z * conj e).re := by
  have h := projected_loss hφ hu he (source_far hφ (hz.trans (proj_norm e hu z)))
  linarith

end LeanLibrary.ExteriorChart
