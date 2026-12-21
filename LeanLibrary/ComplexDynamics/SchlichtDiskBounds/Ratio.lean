module

public import LeanLibrary.ComplexDynamics.SchlichtDiskBounds.Normalize

/-! SchlichtDiskBounds — Ratio. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtDiskBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {a x y z : ℂ} {r t s : ℝ}

theorem distortion (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hl : (1-t)/(1+t)^3 ≤ s) (hu : s ≤ (1+t)/(1-t)^3) :
    1/17 ≤ s ∧ s ≤ 17 ∧ |s-1| ≤ 32*t ∧ |Real.log s| ≤ 32*t := by
  have hp : 0 < 1-t := by linarith
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
  have hh : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) hp.le]
  have hq : (1/2:ℝ)^3 ≤ (1-t)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hb : s ≤ 1+32*t := by
    refine hu.trans ((div_le_iff₀ (by positivity : 0 < (1-t)^3)).mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hq ht]
  have ha : s⁻¹ ≤ 1+32*t := by
    calc
      _ ≤ ((1-t)/(1+t)^3)⁻¹ := by
        rw [← one_div,← one_div ((1-t)/(1+t)^3)]
        exact one_div_le_one_div_of_le (by positivity) hl
      _ ≤ 1+32*t := by
        rw [inv_div,div_le_iff₀ hp]
        nlinarith
  have hd : 1/17 ≤ s := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<17)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : s⁻¹ ≤ 17) hs.le,inv_mul_cancel₀ hs.ne']
  have ht₀ := Real.log_le_sub_one_of_pos hs
  have ht₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at ht₁
  refine ⟨hd,by linarith,abs_le.mpr ⟨?_,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hh' : 0 ≤ (s-1)^2/s := by positivity
  have he : (s-1)^2/s = s+s⁻¹-2 := by field_simp;ring
  linarith

theorem Disk.ratio (h : Disk f a r) (hz : dist z a ≤ r/2) :
    let t := dist z a / r
    let s := ‖deriv f z‖ / ‖deriv f a‖
    1/17 ≤ s ∧ s ≤ 17 ∧ |s-1| ≤ 32*t ∧ |Real.log s| ≤ 32*t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.relative hz
  exact distortion h₁ h₂ h₃ h₄

theorem Disk.radial (h : Disk f a r) (hz : dist z a ≤ r/2) :
    ‖deriv f a‖ * dist z a /4 ≤ dist (f z) (f a) ∧
    dist (f z) (f a) ≤ 4 * ‖deriv f a‖ * dist z a := by
  have hr := h.pos
  have hp := h.center
  let v := (z-a)/(r:ℂ)
  have hv : ‖v‖ = dist z a / r := by
    rw [dist_eq_norm];simp [v,abs_of_pos hr]
  have hb : dist z a/r ≤ 1/2 := by rw [div_le_iff₀ hr];linarith
  have hm : v ∈ ball 0 1 := mem_ball_zero_iff.mpr (by rw [hv]; linarith)
  have he : a+r*v = z := by
    rw [show v = (z-a)/(r:ℂ) from rfl, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')]
    abel
  obtain ⟨hl,hu⟩ := norm_bounds_of_isSchlicht h.schlicht hm
  have h₀ : 0 ≤ dist z a / r := by positivity
  have hx : ‖rescale f a r v‖ = dist (f z) (f a)/(r*‖deriv f a‖) := by
    rw [rescale,he,norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]
  rw [hv,hx] at hl hu
  have h₁ : dist z a / r / 4 ≤ dist (f z) (f a)/(r*‖deriv f a‖) :=
    (div_le_div_of_nonneg_left h₀ (by positivity) (by nlinarith)).trans hl
  have h₂ : dist (f z) (f a)/(r*‖deriv f a‖) ≤ dist z a / r / (1/4) :=
    hu.trans (div_le_div_of_nonneg_left h₀ (by norm_num) (by nlinarith))
  field_simp at h₁ h₂
  constructor <;> linarith

end LeanLibrary.SchlichtDiskBounds
