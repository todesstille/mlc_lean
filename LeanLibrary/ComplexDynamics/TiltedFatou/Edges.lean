module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Sign

/-! Sharper one-sided bounds pointing into the outer edges of the sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem real_norm (hp : 0 < u.re) (hv : |u.im| ≤ 0.72 * u.re) :
    ‖u‖ ≤ 1.233 * u.re := by
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hv
  rw [sq_abs] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← normSq_eq_norm_sq,normSq_apply]
  nlinarith [sq_nonneg u.re]

theorem sharper {c : ℂ} (ha : 10.99 ≤ c.re) (hb : c.re ≤ 11)
    (hi : c.im = -0.68) (hp : 0 < u.re) (hv : |u.im| ≤ 0.72 * u.re)
    (hv' : |(u*c).im| ≤ 0.21 * |(u*c).re| + 3.82 * ‖u‖) : -0.571 * u.re ≤ u.im := by
  have hn := real_norm hp hv
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have h₀ : 0 < (u*c).re := by
    rw [mul_re,hi]
    linarith [mul_le_mul_of_nonneg_left ha hp.le]
  have h₁ := (neg_le_abs _).trans hv'
  rw [abs_of_pos h₀,mul_re,mul_im,hi] at h₁
  by_contra! h
  have h₂ : u.im < 0 := by linarith
  linarith [mul_le_mul_of_nonneg_left hb hp.le,mul_le_mul_of_nonpos_left ha h₂.le]

theorem upper_slope (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) (hz : z ∈ deep upper) :
    -0.571 * (deriv (coord f Φ) z).re ≤ (deriv (coord f Φ) z).im := by
  obtain ⟨ha,hb,_⟩ := center_bounds upper_direction
  exact sharper ha hb (by norm_num [ExteriorStep.center, upper_im])
    (derivative_positive hf hc upper_direction hz)
    (derivative_ratio hf hc upper_direction hz) (projected_cone hf hc upper_direction hz)

theorem lower_slope (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (hz : z ∈ deep (conj upper)) :
    (deriv (coord f Φ) z).im ≤ 0.571 * (deriv (coord f Φ) z).re := by
  obtain ⟨ha,hb,_⟩ := center_bounds upper_direction
  have hh := projected_cone hf hc lower_direction hz
  have hu := derivative_ratio hf hc lower_direction hz
  have he : conj (ExteriorStep.center (conj upper) 1.36) =
      ExteriorStep.center upper 1.36 := by
        unfold ExteriorStep.center
        rw [map_add,map_mul,conj_ofReal,starRingEnd_self_apply,
          show conj (9.82:ℂ) = 9.82 by apply Complex.ext <;> rw [show (9.82:ℂ) = ↑(9.82:ℝ) by norm_num,conj_ofReal]]
  have hx := sharper (u := conj (deriv (coord f Φ) z)) ha hb
    (by norm_num [ExteriorStep.center, upper_im])
    (by simpa only [conj_re] using derivative_positive hf hc lower_direction hz)
    (by simpa only [conj_im,conj_re,abs_neg] using hu)
    (by rw [← he, ← map_mul,conj_im,abs_neg,conj_re,norm_conj]; exact hh)
  rw [conj_re,conj_im] at hx
  linarith

end LeanLibrary.TiltedFatou
