module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Shift

/-! The derivative of the inverse chart from the two-point inequality. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

theorem J_deriv (ht : t ≠ 0) : HasDerivAt J (-1.14 / t^2 + 0.1) t := by
  apply ((((hasDerivAt_id' t).inv ht).const_mul 1.14).add
    ((hasDerivAt_id' t).const_mul 0.1) |>.sub_const 0.18).congr_deriv
  ring

theorem pre_deriv (hφ : IsNormalizer φ) (hz : 12.5 < ‖z‖) :
    deriv (normal φ) (pre φ z) * deriv (pre φ) z = -1.14 / z^2 := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have he : normal φ ∘ pre φ =ᶠ[𝓝 z] fun z => 1.14 / z := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)]
      with u hu using (pre_basic hφ (le_of_lt hu)).2.1
  have ha := (normal_regular_at hφ (pre_basic hφ hz.le).1).1
  rw [← deriv_comp z ha.differentiableAt (pre_analytic hφ hz.le).differentiableAt,he.deriv_eq]
  erw [((hasDerivAt_const _ (1.14 : ℂ)).div (hasDerivAt_id' z) hn).deriv]
  ring

theorem source_deriv (hφ : IsNormalizer φ) (hz : 12.5 < ‖z‖) :
    deriv (source φ) z * Golusin.quotient (normal φ) 0 (pre φ z) =
      1 - 0.1 / 1.14 * pre φ z ^ 2 := by
  obtain ⟨_,he,hn⟩ := pre_basic hφ hz.le
  have hp := pre_deriv hφ hz
  have hf := normal_schlicht hφ
  have hd := (J_deriv hn).comp z (pre_analytic hφ hz.le).differentiableAt.hasDerivAt
  have hzn := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  change deriv (J ∘ pre φ) z * _ = _
  rw [hd.deriv, Golusin.quotient, hf.deriv_zero, hf.map_zero, he, sub_zero, sub_zero]
  generalize pre φ z = t at *
  generalize deriv (pre φ) z = V at *
  generalize deriv (normal φ) t = D at *
  rw [show (-1.14 / t ^ 2 + 0.1) * V * (1 * D * t ^ 2 / (1.14 / z) ^ 2) =
      (-1.14 / t^2 + 0.1) * (D * V) * t^2 / (1.14 / z)^2 by ring, hp]
  field_simp
  ring

theorem normal_quotient (hφ : IsNormalizer φ) (hz : 23.38 ≤ ‖z‖) :
    ‖1 - Golusin.quotient (normal φ) 0 (pre φ z)‖ ≤ 0.0031 := by
  have ht := pre_deep hφ hz
  have h : ‖pre φ z‖^2 ≤ 0.055^2 := by gcongr
  have ha := quotient_error (normal_schlicht hφ) (by linarith : ‖pre φ z‖^2 ≤ 1/2)
    (pre_basic hφ (by linarith : 12.5 ≤ ‖z‖)).2.2
  refine ha.trans ((show ‖pre φ z‖^2 / (1 - ‖pre φ z‖^2)^2 ≤
    0.055^2 / (1 - 0.055^2)^2 by gcongr).trans (by norm_num))

theorem source_deriv_bound (hφ : IsNormalizer φ) (hz : 23.38 ≤ ‖z‖) :
    ‖deriv (source φ) z - 1‖ ≤ 0.0034 := by
  let q := Golusin.quotient (normal φ) 0 (pre φ z)
  have he : ‖1 - q‖ ≤ 0.0031 := normal_quotient hφ hz
  have hl : 0.9969 ≤ ‖q‖ := by
    have := norm_le_norm_sub_add (1:ℂ) q
    rw [norm_one] at this
    linarith
  have hb : ‖(0.1:ℂ) / 1.14 * pre φ z ^ 2‖ ≤ 0.00027 := by
    rw [norm_mul, norm_div, norm_pow]
    norm_num
    nlinarith [pre_deep hφ hz, norm_nonneg (pre φ z)]
  apply le_of_mul_le_mul_right _ (show 0 < ‖q‖ by linarith)
  rw [← norm_mul,sub_mul,one_mul,source_deriv hφ (by linarith), sub_right_comm]
  exact (norm_sub_le _ _).trans (by linarith)

end LeanLibrary.ExteriorChart
