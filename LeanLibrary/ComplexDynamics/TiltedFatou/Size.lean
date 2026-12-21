module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Edges

/-! Absolute lower and upper bounds without taking a logarithmic branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem scale_bounds {v d E : ℂ} (hd : ‖1-d‖ ≤ 0.16)
    (hE : ‖E‖ ≤ -Real.log (1-0.43^2) / 2) (he : exp (2*E) * d = v^2) :
    0.827 ≤ ‖v‖ ∧ ‖v‖ ≤ 1.194 := by
  have hh : ‖2*E‖ ≤ -Real.log (1-0.43^2) := by
    rw [norm_mul,norm_ofNat]
    linarith
  have hl := abs_le.mp ((abs_re_le_norm (2*E)).trans hh)
  have hlo : 1-0.43^2 ≤ Real.exp (2*E).re := by
    rw [neg_neg] at hl
    exact (Real.log_le_iff_le_exp (by norm_num)).mp hl.1
  have hhi : Real.exp (2*E).re ≤ (1-0.43^2)⁻¹ := by
    have := Real.exp_le_exp.mpr hl.2
    rwa [Real.exp_neg,Real.exp_log (by norm_num)] at this
  have hlo' : 0.84 ≤ ‖d‖ := by
    have := norm_le_norm_sub_add (1:ℂ) d
    rw [norm_one] at this
    linarith
  have hhi' : ‖d‖ ≤ 1.16 := by
    have := norm_le_norm_sub_add d 1
    rw [norm_one,norm_sub_rev] at this
    linarith
  have hi := congrArg norm he
  rw [norm_mul,norm_exp,norm_pow] at hi
  constructor
  · rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), ← hi]
    exact (show (0.827:ℝ)^2 ≤ (1-0.43^2)*0.84 by norm_num).trans
      (mul_le_mul hlo hlo' (by norm_num) (Real.exp_pos _).le)
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← hi]
    exact (mul_le_mul hhi hhi' (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem step_norm (he : Direction e) (hw : ‖w - ExteriorStep.center e 1.36‖ ≤ 3.732) :
    7.25 ≤ ‖w‖ ∧ ‖w‖ ≤ 14.76 := by
  obtain ⟨hl,hu,hi⟩ := center_bounds he
  let c := ExteriorStep.center e 1.36
  have hc : ‖c‖ ≤ 11.025 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),← normSq_eq_norm_sq,normSq_apply]
    have hk := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hi
    rw [sq_abs] at hk
    unfold c
    nlinarith
  have h := norm_le_norm_sub_add w c
  have h' := norm_le_norm_sub_add c w
  rw [norm_sub_rev] at h'
  change ‖w-c‖ ≤ _ at hw
  change 10.99 ≤ c.re at hl
  constructor <;> linarith [re_le_norm c]

theorem derivative_size (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : z ∈ deep e) :
    0.056 ≤ ‖deriv (coord f Φ) z‖ ∧ ‖deriv (coord f Φ) z‖ ≤ 0.22 ∧
    (f ∈ analyticClass → ‖deriv (coord f Φ) z‖ ≤ 0.165) := by
  obtain ⟨E,hE,hL⟩ := deep_estimate hf hc he hz
  obtain ⟨hp,hq⟩ := scale_bounds (common_deriv hf he hz) hL hE
  rw [norm_mul] at hp hq
  obtain ⟨a,ha,hb,hs⟩ := common_far hf he hz
  have ha0 : 0 < a := by linarith
  have han := ofReal_ne_zero.mpr ha0.ne'
  have hu : ‖(F f z - z) / a - ExteriorStep.center e 1.36‖ ≤ 3.732 := by
    rw [div_sub' han, norm_div,norm_real,Real.norm_of_nonneg ha0.le, div_le_iff₀ ha0]
    rwa [mul_comm (3.732:ℝ)]
  obtain ⟨hl,hh⟩ := step_norm he hu
  rw [norm_div,norm_real,Real.norm_of_nonneg ha0.le,le_div_iff₀ ha0] at hl
  rw [norm_div,norm_real,Real.norm_of_nonneg ha0.le,div_le_iff₀ ha0] at hh
  have hn := norm_nonneg (deriv (coord f Φ) z)
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (show ‖F f z - z‖ ≤ 14.76 by linarith) hn]
  · linarith [mul_le_mul_of_nonneg_left (show 5.4375 ≤ ‖F f z - z‖ by linarith) hn]
  · rintro ⟨φ,hφ,h⟩
    have hs' := (step_norm he (far_disk (f := f) (φ := φ) ⟨hφ,h⟩ he hz)).1
    linarith [mul_le_mul_of_nonneg_left hs' hn]

theorem derivative_re (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ)
    (he : Direction e) (hz : z ∈ deep e) :
    0.045 ≤ (deriv (coord f Φ) z).re := by
  have h := real_norm (derivative_positive hf hc he hz) (derivative_ratio hf hc he hz)
  linarith [(derivative_size hf hc he hz).1]

end LeanLibrary.TiltedFatou
