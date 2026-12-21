module

public import LeanLibrary.ComplexDynamics.ExternalCoordinate.Analytic
public import LeanLibrary.ComplexDynamics.ExteriorChart.Tail

/-! Inverse of the ellipse chart and uniform control of the inverse parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

/-- Coordinate in the punctured unit disk of the input z in the dynamical
plane at infinity. -/
def pre (φ : ℂ → ℂ) (z : ℂ) :=
  invFunOn (normal φ) (ball 0 1) (1.14 / z)

def source (φ : ℂ → ℂ) (z : ℂ) := J (pre φ z)

theorem pre_basic (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) :
    pre φ z ∈ ball (0:ℂ) 1 ∧ normal φ (pre φ z) = 1.14 / z ∧ pre φ z ≠ 0 := by
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : 1.14 / z ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hn)]
    norm_num
    linarith
  have hf := normal_schlicht hφ
  obtain ⟨t,ht,he⟩ := ball_one_fourth_subset_image_of_isSchlicht hf hy
  have hp : pre φ z = t := by
    unfold pre
    rw [← he]
    exact hf.injOn.leftInvOn_invFunOn ht
  rw [hp]
  refine ⟨ht,he,fun h => ?_⟩
  rw [h,hf.map_zero] at he
  exact div_ne_zero (by norm_num : (1.14:ℂ) ≠ 0) hn he.symm

theorem pre_bound (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 1.14 * (1+r)^2 ≤ r * ‖z‖) : ‖pre φ z‖ ≤ r := by
  obtain ⟨ht,he,_⟩ := pre_basic hφ hz
  have hl := (norm_bounds_of_isSchlicht (normal_schlicht hφ) ht).1
  rw [he, norm_div] at hl
  norm_num at hl
  have hs : 0 < ‖z‖ := by linarith
  have hv := (div_le_div_iff₀ (by positivity) hs).mp hl
  have hu := mem_ball_zero_iff.mp ht
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_right hb (norm_nonneg (pre φ z))
  have h₂ := mul_le_mul_of_nonneg_right hv hr.le
  have h₃ := mul_pos (sub_pos.mpr h) (sub_pos.mpr
    ((mul_le_of_le_one_left (norm_nonneg _) hr').trans_lt hu))
  nlinarith only [h₁,h₂,h₃]

theorem pre_small (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) : ‖pre φ z‖ ≤ 0.115 :=
  pre_bound hφ hz (by norm_num) (by norm_num) (by norm_num; linarith)

theorem pre_deep (hφ : IsNormalizer φ) (hz : 23.38 ≤ ‖z‖) : ‖pre φ z‖ ≤ 0.055 :=
  pre_bound hφ (by linarith) (by norm_num) (by norm_num) (by norm_num; linarith)

theorem normal_regular_at (hφ : IsNormalizer φ) (ht : t ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ (normal φ) t ∧ deriv (normal φ) t ≠ 0 := by
  have hf := normal_schlicht hφ
  have ha := hf.differentiableOn.analyticOnNhd isOpen_ball t ht
  exact ⟨ha,(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨_,isOpen_ball.mem_nhds ht,hf.injOn⟩⟩

theorem pre_analytic (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) : AnalyticAt ℂ (pre φ) z := by
  obtain ⟨ht,he,_⟩ := pre_basic hφ hz
  obtain ⟨ha,hd⟩ := normal_regular_at hφ ht
  have hx := (ExternalCoordinate.inverse_regular_at isOpen_ball ht ha hd
    (normal_schlicht hφ).injOn.leftInvOn_invFunOn).1
  rw [he] at hx
  exact hx.comp (analyticAt_const.fun_div analyticAt_id (norm_pos_iff.mp (by linarith)))

theorem source_analytic (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) : AnalyticAt ℂ (source φ) z := by
  have ha := pre_analytic hφ hz
  exact ((analyticAt_const.fun_mul (ha.fun_inv (pre_basic hφ hz).2.2)).fun_add
    (analyticAt_const.fun_mul ha)).fun_sub analyticAt_const

theorem source_inj (hφ : IsNormalizer φ) : InjOn (source φ) {z | 12.5 ≤ ‖z‖} := by
  intro z hz w hw he
  obtain ⟨ht,hz',hn⟩ := pre_basic hφ hz
  obtain ⟨hu,hw',hm⟩ := pre_basic hφ hw
  have ha := J_inj (mem_ball_zero_iff.mp ht) (mem_ball_zero_iff.mp hu) hn hm he
  rw [ha,hw'] at hz'
  simp only [div_eq_mul_inv] at hz'
  exact inv_injective (mul_left_cancel₀ (by norm_num : (1.14:ℂ) ≠ 0) hz'.symm)

theorem source_outside (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) : source φ z ∉ ellipse :=
  J_outside (mem_ball_zero_iff.mp (pre_basic hφ hz).1) (pre_basic hφ hz).2.2

theorem source_eval (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) :
    φ (L (source φ z)) = -4 / z := by
  obtain ⟨_,he,hn⟩ := pre_basic hφ hz
  rw [normal,param_eq hn] at he
  unfold source
  linear_combination (-4 / 1.14) * he

theorem source_range (hφ : IsNormalizer φ) (hz : 12.5 ≤ ‖z‖) : -4 / z ∈ φ '' domainV :=
  ⟨_, mem_insert_of_mem _ (mem_image_of_mem L (source_outside hφ hz)), source_eval hφ hz⟩

end LeanLibrary.ExteriorChart
