module

public import LeanLibrary.ComplexDynamics.ParabolicCorrespondence.Result

/-! Avoiding the branch cut in Kapiamba (v1), Lemma 6.8. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitSlit

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

open LeanLibrary.ParabolicCorrespondence

open LeanLibrary.LogarithmicRotation LeanLibrary.CylinderProjection
variable {ε δ : ℝ} {β : ℂ}

/-- For z in a sector based at 1, the ratio of angle to log-radius
is bounded by the same aperture, at every scale. -/
theorem logarithm (hδ : 0 ≤ δ) (hz : 1 < z.re) (hi : |z.im| ≤ δ*(z.re-1)) :
    |(Complex.log z).im| ≤ δ * (Complex.log z).re := by
  have hp : 0 < z.re := by linarith
  have ht := Real.le_tan (abs_nonneg _) (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have hs : |z.arg| ≤ |Real.tan z.arg| := by
    refine ht.trans ?_
    rcases le_total 0 z.arg with hh|hh
    · rw [abs_of_nonneg hh];exact le_abs_self _
    rw [abs_of_nonpos hh,Real.tan_neg]
    exact neg_le_abs _
  rw [Complex.log_im,Complex.log_re]
  rw [tan_arg,abs_div,abs_of_pos hp] at hs
  refine hs.trans ((div_le_div_of_nonneg_right hi hp.le).trans ?_)
  rw [show δ*(z.re-1)/z.re = δ*(1-z.re⁻¹) by field_simp]
  exact mul_le_mul_of_nonneg_left ((Real.one_sub_inv_le_log_of_pos hp).trans
    (Real.log_le_log hp (re_le_norm _))) hδ

theorem integer_cone (hδ : 0 ≤ δ)
    (hr : 1 < (factor a w).re) (hi : |(factor a w).im| ≤ δ*((factor a w).re-1)) :
    ∃ k : ℤ, |(a*w).re - k| ≤ δ * |(a*w).im| := by
  have hh := logarithm hδ hr hi
  have h := Complex.exp_log (show factor a w ≠ 0 from Complex.exp_ne_zero _)
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  change Complex.log (factor a w) = -kappa*a*w + k*kappa at hk
  rw [show -kappa*a*w + k*kappa = -kappa*(a*w-k) by ring] at hk
  have hi' (v : ℂ) : (-kappa*v).im = -(2*Real.pi*v.re) := by
    simp [kappa,mul_re,mul_im]
  have hr' (v : ℂ) : (-kappa*v).re = 2*Real.pi*v.im := by
    simp [kappa,mul_re,mul_im]
  rw [hk,hi',hr',abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),
    sub_re,intCast_re,sub_im,intCast_im,sub_zero] at hh
  refine ⟨k,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * Real.pi by positivity)
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (a*w).im)
    (show (0:ℝ) ≤ δ*(2*Real.pi) by positivity)]

end LeanLibrary.TransitSlit
