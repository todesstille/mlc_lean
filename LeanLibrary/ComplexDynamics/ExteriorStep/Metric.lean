module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Uniform

/-! A uniform bound of 0.43 in the disk coordinate of the half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

open LeanLibrary.NearParabolicFamily
variable {e : ℂ} {s a b : ℝ}

theorem shifted_center (he : Direction e) : ‖center e 1.36 - 4.9 * e‖ ≤ 7.6 := by
  have hh : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,he.unit,one_pow]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 7.6), ← normSq_eq_norm_sq,
    normSq_apply]
  norm_num [center]
  nlinarith [he.lo,he.hi]

theorem metric_disk (hf : f ∈ baseClass) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) :
    ∃ a : ℝ, 0.75 ≤ a ∧ a ≤ 1 ∧ ‖F f z - z - a * (4.9 * e)‖ ≤ a * 11.4 := by
  obtain ⟨a,ha,hb,hc⟩ := common_far hf he hz
  refine ⟨a,ha,hb,?_⟩
  have ha0 : 0 ≤ a := by linarith
  rw [show F f z - z - ↑a * (4.9 * e) =
    (F f z - z - a * center e 1.36) + a * (center e 1.36 - 4.9 * e) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_real, Real.norm_of_nonneg ha0]
  linarith [mul_le_mul_of_nonneg_left (shifted_center he) ha0]

theorem disk_square (he : Direction e) (ha : 0 ≤ a)
    (hw : ‖w - a * (4.9 * e)‖ ≤ a * 11.4) :
    ‖w‖ ^ 2 ≤ 9.8 * a * (w * conj e).re + 105.95 * a^2 := by
  have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hw
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
    norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ha, he.unit,
    show ‖(4.9:ℂ)‖ = 4.9 by norm_num] at hb
  have h : (w * conj (a * (4.9 * e))).re = 4.9 * a * (w * conj e).re := by
    simp [mul_re,mul_im]
    ring
  rw [h] at hb
  linarith

theorem norm_step_sq (he : Direction e) (s : ℝ) (w : ℂ) :
    ‖(↑(2*s) : ℂ) * e + w‖^2 = ‖w‖^2 + 4 * s * (w * conj e).re + 4 * s^2 := by
  rw [add_comm, ← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq,
    normSq_mul, normSq_ofReal, normSq_eq_norm_sq, he.unit, map_mul, conj_ofReal,
    mul_comm (↑(2*s):ℂ), ← mul_assoc w, mul_re _ (↑(2*s):ℂ), ofReal_re, ofReal_im]
  ring

theorem metric_ratio (he : Direction e) (hw : 0 ≤ (w * conj e).re)
    (hs : 10.88 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : ‖w - a * (4.9 * e)‖ ≤ a * 11.4) :
    ‖w / (↑(2*s) * e + w)‖ ≤ 0.43 := by
  have ht := disk_square he ha hd
  have hb : ‖w‖ ^ 2 ≤ 9.8 * (w * conj e).re + 105.95 := by
    nlinarith [mul_le_of_le_one_left hw ha']
  have hh := norm_step_sq he s w
  have h₀ : 0 < ‖↑(2*s) * e + w‖^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) hw,sq_nonneg ‖w‖]
  have h₁ : 0 < ‖↑(2*s) * e + w‖ := by
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at h₀; norm_num at h₀)
  rw [norm_div,div_le_iff₀ h₁, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,hh]
  nlinarith [mul_le_mul_of_nonneg_right hs hw]

theorem half_ratio (hf : f ∈ baseClass) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) :
    ‖(F f z - z) / (Golusin.step e 12.5 z + (F f z - z))‖ ≤ 0.43 := by
  obtain ⟨a,ha,hb,hc⟩ := metric_disk hf he hz
  have hx := (advance hf he (by linarith : 12.5 ≤ (z * conj e).re)).1
  apply metric_ratio he _ (by linarith) (by linarith) hb hc
  rw [sub_mul,sub_re]
  linarith

end LeanLibrary.ExteriorStep
