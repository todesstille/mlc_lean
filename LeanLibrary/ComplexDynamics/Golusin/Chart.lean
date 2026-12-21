module

public import LeanLibrary.ComplexDynamics.Golusin.Disk

/-! Transport of the sharp two-point bound by a fractional linear chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Golusin

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

variable {γ η : ℝ → ℂ} {f g : ℂ → ℂ} {z w c : ℂ} {r R : ℝ}

variable {S : Set ℂ} {a b t : ℂ}

/-- Fractional linear parametrization sending zero to z. -/
def chart (z a b t : ℂ) := z + a * t / (1 + b * t)

theorem chart_deriv (z a : ℂ) (ht : 1 + b * t ≠ 0) :
    HasDerivAt (chart z a b) (a / (1 + b * t)^2) t := by
  apply ((hasDerivAt_const _ z).add (((hasDerivAt_id' t).const_mul a).div
    (((hasDerivAt_id' t).const_mul b).const_add 1) ht)).congr_deriv
  ring

theorem chart_inj (z : ℂ) (ha : a ≠ 0) (hb : ∀ t ∈ S, 1 + b * t ≠ 0) :
    InjOn (chart z a b) S := by
  intro u hu v hv h
  have he := (div_eq_div_iff (hb u hu) (hb v hv)).mp (add_left_cancel h)
  apply mul_left_cancel₀ ha
  linear_combination he

theorem chart_quotient (hf : AnalyticOnNhd ℂ f S)
    (hz : z ∈ S) (ht : 1 + b * t ≠ 0) (hy : chart z a b t ∈ S) :
    quotient (f ∘ chart z a b) 0 t = quotient f z (chart z a b t) := by
  have ho : chart z a b 0 = z := by simp [chart]
  have h := (hf _ (ho.symm ▸ hz : chart z a b 0 ∈ S)).differentiableAt.hasDerivAt.comp 0
    (chart_deriv z a (show 1 + b * 0 ≠ 0 by simp))
  have k := (hf _ hy).differentiableAt.hasDerivAt.comp t (chart_deriv z a ht)
  rw [quotient, quotient, h.deriv, k.deriv, comp_apply, comp_apply, ho,
    show chart z a b t - z = a * t / (1 + b * t) by simp [chart]]
  congr 1
  rw [div_pow]
  ring

/-- Only inclusion of the chart image and one marked preimage are required. -/
theorem chart_bound (hf : AnalyticOnNhd ℂ f S) (hi : InjOn f S)
    (ha : a ≠ 0) (hb : ∀ t ∈ ball (0:ℂ) 1, 1 + b * t ≠ 0)
    (hm : MapsTo (chart z a b) (ball 0 1) S)
    (ht : ‖t‖ < 1) (hn : t ≠ 0) :
    ∃ L : ℂ, exp L = quotient f z (chart z a b t) ∧ ‖L‖ ≤ cost t 1 := by
  have hc : AnalyticOnNhd ℂ (chart z a b) (ball 0 1) :=
    fun u hu => analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_div
      (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)) (hb u hu))
  have hz : z ∈ S := by simpa [chart] using hm (mem_ball_self zero_lt_one)
  have ht' := mem_ball_zero_iff.mpr ht
  rw [← chart_quotient hf hz (hb t ht') (hm ht')]
  exact center (hf.comp hc hm) (hi.comp (chart_inj z ha hb) hm) ht hn

theorem chart_pole (hb : ‖b‖ ≤ 1) (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) :
    1 + b * t ≠ 0 := by
  apply slitPlane_ne_zero
  apply mem_slitPlane_of_norm_lt_one
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (mem_ball_zero_iff.mp ht)

theorem chart_two_point (hf : AnalyticOnNhd ℂ f S) (hi : InjOn f S)
    (ha : a ≠ 0) (hb : ‖b‖ ≤ 1)
    (hm : MapsTo (chart z a b) (ball 0 1) S)
    (hn : w ≠ z) (hp : ‖w - z‖ < ‖a - b * (w - z)‖) :
    ∃ L : ℂ, exp L = quotient f z w ∧ ‖L‖ ≤ cost ((w - z) / (a - b * (w - z))) 1 := by
  have hd := (norm_nonneg _).trans_lt hp
  have ht : ‖(w - z) / (a - b * (w - z))‖ < 1 := by
    rwa [norm_div, div_lt_one hd]
  have hx := chart_bound hf hi ha (chart_pole hb) hm ht
    (div_ne_zero (sub_ne_zero.mpr hn) (norm_pos_iff.mp hd))
  have he : chart z a b ((w - z) / (a - b * (w - z))) = w := by
    have hc := chart_pole hb _ (mem_ball_zero_iff.mpr ht)
    have hne := norm_pos_iff.mp hd
    unfold chart
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hc]
    generalize w - z = d at hne ⊢
    simp only [div_eq_mul_inv]
    linear_combination d * mul_inv_cancel₀ hne
  rwa [he] at hx

theorem chart_maps (ha : a ≠ 0) (hb : ‖b‖ ≤ 1) :
    MapsTo (chart z a b) (ball 0 1) {w | ‖w - z‖ < ‖a - b * (w - z)‖} := by
  intro t ht
  have hn := chart_pole hb t ht
  have he : a - b * (a * t / (1 + b * t)) = a / (1 + b * t) := by
    field_simp [hn]
    ring
  simp only [mem_ofPred_eq, chart, add_sub_cancel_left, he, norm_div, norm_mul]
  exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha)
    (mem_ball_zero_iff.mp ht)) (norm_pos_iff.mpr hn)

end LeanLibrary.Golusin
