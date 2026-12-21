module

public import LeanLibrary.ComplexDynamics.TruncatedWake.Result

/-! A real time coordinate with telescoping error for a quadratic passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

def advance (b x : ℝ) := x + (x^2 + b^2)

def time (b x : ℝ) := arctan (x/b) / b + log (x^2 + b^2) / 2

theorem arctan_floor (hx : 0 ≤ x) : x / (1 + x^2) ≤ arctan x := by
  have hh := sin_le (show 0 ≤ 2 * arctan x from mul_nonneg (by norm_num) (arctan_nonneg.mpr hx))
  rw [sin_two_mul,sin_arctan,cos_arctan, mul_div_assoc' 2 x,div_mul_div_comm,
    ← sq,sq_sqrt (by positivity)] at hh
  rw [mul_one,mul_div_assoc] at hh
  linarith

theorem step (hb : 0 < b) (hx : 0 < 1+x) :
    time b (advance b x) - time b x =
      arctan (b/(1+x)) / b + log ((1+x)^2+b^2) / 2 := by
  have h : x/b * (b/(1+x)) < 1 := by
    rw [div_mul_div_comm,mul_comm x b,mul_div_mul_left _ _ hb.ne',div_lt_iff₀ hx]
    linarith
  have h₁ := arctan_add h
  have h₂ : (x/b + b/(1+x)) / (1-x/b*(b/(1+x))) = advance b x / b := by
    rw [div_eq_iff (sub_pos.mpr h).ne']
    unfold advance
    field_simp
    ring
  rw [h₂] at h₁
  have h₃ : advance b x ^ 2+b^2 = (x^2+b^2)*((1+x)^2+b^2) := by unfold advance;ring
  rw [time,time,h₃,log_mul (by positivity) (by positivity),← h₁]
  ring

theorem log_part (hb : 0 < b) (hx : 0 < 1+x) :
    x/(1+x) ≤ log ((1+x)^2+b^2) / 2 ∧
    log ((1+x)^2+b^2) / 2 ≤ x + (x^2+b^2)/2 := by
  constructor
  · have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at hh
    have hh' := log_le_log (by positivity : 0 < (1+x)^2)
      (le_add_of_nonneg_right (sq_nonneg b))
    rw [log_pow] at hh'
    norm_num at hh'
    rw [show x/(1+x) = 1 - (1+x)⁻¹ by field_simp;ring]
    linarith
  nlinarith [log_le_sub_one_of_pos (show 0 < (1+x)^2+b^2 by positivity)]

end LeanLibrary.RealPassage
