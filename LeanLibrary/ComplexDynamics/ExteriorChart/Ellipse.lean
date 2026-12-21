module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Result
public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Result
public import LeanLibrary.ComplexDynamics.Golusin.Result

/-! The exterior ellipse and the exact Joukowski parametrization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- The parameter zero corresponds to infinity. -/
def J (t : ℂ) : ℂ := 1.14 * t⁻¹ + 0.1 * t - 0.18

theorem ellipse_unit (hz : z ∉ ellipse) : 1 < ‖z‖ := by
  by_contra! h
  have hn := (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1)).mpr h
  rw [← normSq_eq_norm_sq, normSq_apply] at hn
  apply hz
  change ((z.re + 0.18) / 1.24) ^ 2 + (z.im / 1.04) ^ 2 ≤ 1
  norm_num at hn ⊢
  nlinarith [sq_nonneg (z.re - 1014/2375)]

theorem axes (hr : 0 < r) (hr' : r < 1) :
    1.24 < 1.14 / r + 0.1 * r ∧ 1.04 < 1.14 / r - 0.1 * r := by
  constructor
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hr]
    norm_num
    nlinarith [sq_nonneg (1-r)]
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hr]
    norm_num
    nlinarith

theorem axis_stretch {X a b : ℝ} (hb : 0 < b) (ha : b < a) :
    X^2 ≤ (X * a / b)^2 ∧ (X ≠ 0 → X^2 < (X * a / b)^2) := by
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  have he := (sq_lt_sq₀ hb.le (hb.trans ha).le).mpr ha
  exact ⟨by gcongr,fun hx => (lt_div_iff₀ (by positivity)).mpr (by gcongr)⟩

theorem J_outside (ht : ‖t‖ < 1) (hn : t ≠ 0) : J t ∉ ellipse := by
  have hr := norm_pos_iff.mpr hn
  have ha := axes hr ht
  have he : (J t).re + 0.18 = (t.re / ‖t‖) * (1.14 / ‖t‖ + 0.1 * ‖t‖) := by
    norm_num [J, mul_re, inv_re, normSq_eq_norm_sq]
    field_simp
  have hi : (J t).im = (-t.im / ‖t‖) * (1.14 / ‖t‖ - 0.1 * ‖t‖) := by
    norm_num [J, mul_im, inv_im, normSq_eq_norm_sq]
    field_simp
    ring
  have hs : (t.re / ‖t‖)^2 + (-t.im / ‖t‖)^2 = 1 := by
    rw [div_pow, div_pow, neg_sq, ← add_div, ← normSq_eq_norm_sq, normSq_apply, div_eq_iff]
    · ring
    · simpa only [normSq_apply] using (normSq_pos.mpr hn).ne'
  obtain ⟨h₁,h₂⟩ := axis_stretch (X := t.re / ‖t‖) (by norm_num) ha.1
  obtain ⟨h₃,h₄⟩ := axis_stretch (X := -t.im / ‖t‖) (by norm_num) ha.2
  intro h
  change (((J t).re + 0.18) / 1.24)^2 + ((J t).im / 1.04)^2 ≤ 1 at h
  rw [he,hi] at h
  by_cases hx : t.re / ‖t‖ = 0
  · have hy : -t.im / ‖t‖ ≠ 0 := by intro hy; simp [hx,hy] at hs
    linarith [h₄ hy]
  · linarith [h₂ hx]

theorem J_inj (ht : ‖t‖ < 1) (hu : ‖u‖ < 1)
    (ht' : t ≠ 0) (hu' : u ≠ 0) (he : J t = J u) : t = u := by
  have hn : (1.14 : ℂ) - 0.1 * (t * u) ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_mul, norm_mul]
    have hm := (mul_le_of_le_one_right (norm_nonneg t) hu.le).trans_lt ht
    norm_num
    linarith
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t-u) * (1.14 - 0.1 * (t*u)) = 0 by
    unfold J at he
    field_simp [ht',hu'] at he
    linear_combination -he)).resolve_right hn

theorem L_inj (hz : 1 < ‖z‖) (hw : 1 < ‖w‖) (he : L z = L w) : z = w := by
  have hn : 1 - z * w ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm
    (by rw [norm_one,norm_mul]; exact (one_lt_mul_of_lt_of_le hz hw.le).ne))
  have hs : ∀ a : ℂ, 1 < ‖a‖ → 1 + a ≠ 0 := by
    intro a ha he
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at ha
    exact ha.false
  rw [L, L, div_eq_div_iff (pow_ne_zero 2 (hs z hz)) (pow_ne_zero 2 (hs w hw))] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w) * (1-z*w) = 0 by linear_combination -(1/4) * he)).resolve_right hn

end LeanLibrary.ExteriorChart
