module

public import LeanLibrary.ComplexDynamics.FlightClock.Result

/-! From a physical Green height to a bounded reciprocal phase with unit time coefficient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayPhaseWindow

open Function Set Filter Metric Topology Complex
open LeanLibrary.FlightClock LeanLibrary.OuterBridge LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MeridianArc
variable {n l m q N k J : ℕ} {a D A h H t : ℝ} {w e s : ℂ}

/-- Locate a whole window index by comparing positive powers only. -/
theorem choose (ha : 1 < a) (hm : J+l ≤ m)
    (hA : (a^J)⁻¹ ≤ A) (hA' : A ≤ 1) (ht : (a^(m+l))⁻¹ ≤ t)
    (ht' : t ≤ (a^(m-l))⁻¹) :
    ∃ r : ℕ, m ≤ r+J+l ∧ r ≤ m+l+1 ∧ ∃ b ∈ Icc 1 a, t = A*b/a^r := by
  have ha' : 0 < a := by linarith
  have h₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h₁ : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h₂ : t ≤ A := ht'.trans ((inv_anti₀ (by positivity)
    (pow_le_pow_right₀ ha.le (show J ≤ m-l by omega))).trans hA)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div h₀).mpr h₂) ha
  have h₃ : i ≤ m+l := by
    rw [← pow_le_pow_iff_right₀ ha]
    refine hi.trans ((div_le_iff₀ h₀).mpr ?_)
    rw [mul_comm]
    exact hA'.trans ((inv_le_iff_one_le_mul₀ (by positivity)).mp ht)
  have h₄ : m-l ≤ i+1+J := by
    rw [← pow_le_pow_iff_right₀ ha,pow_add]
    have he : (a^J)⁻¹ ≤ a^(i+1)*(a^(m-l))⁻¹ :=
      hA.trans (((div_lt_iff₀ h₀).mp hi').le.trans
        (mul_le_mul_of_nonneg_left ht' (by positivity)))
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at he
    exact he
  refine ⟨i+1,by omega,by omega,t*a^(i+1)/A,⟨?_,?_⟩,?_⟩
  · rw [one_le_div h₁,mul_comm]
    exact ((div_lt_iff₀ h₀).mp hi').le
  · rw [div_le_iff₀ h₁,pow_succ]
    linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ h₀).mp hi) ha'.le]
  · field_simp

theorem shift (hD : 0 ≤ D) (hs : ‖s+2*D‖ ≤ D/1024)
    (hl : m ≤ k+J+l) (hu : k ≤ m+l+1) (N : ℕ) :
    ‖s + ((m:ℂ) - (↑(N+k:ℕ):ℂ))‖ ≤ 3*D + J + l + 1 + N := by
  have hh : ‖s‖ ≤ 3*D := by
    have hh := norm_sub_le (s+2*D) (2*D)
    rw [add_sub_cancel_right,norm_mul,Complex.norm_of_nonneg hD] at hh
    norm_num at hh
    linarith
  have hg : ‖(m:ℂ) - (↑(N+k:ℕ):ℂ)‖ ≤ (J:ℝ)+l+1+N := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      norm_real,Real.norm_eq_abs,abs_le]
    push_cast
    have h₁ : (m:ℝ) ≤ k+J+l := by exact_mod_cast hl
    have h₂ : (k:ℝ) ≤ m+l+1 := by exact_mod_cast hu
    constructor <;> linarith
  exact (norm_add_le _ _).trans (by linarith)

end LeanLibrary.RayPhaseWindow
