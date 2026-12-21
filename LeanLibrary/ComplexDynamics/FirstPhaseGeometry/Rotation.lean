module

public import LeanLibrary.ComplexDynamics.PrimaryPhaseExclusion.Result

/-! Part I §4. Geometry of a fixed point close to a unit fraction rotation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstPhaseGeometry

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}



theorem trig (hp : 8 ≤ P) :
    4 ≤ P*Real.sin (2*Real.pi/P) ∧ P*Real.sin (2*Real.pi/P) ≤ 8 ∧
    8 ≤ P^2*(1-Real.cos (2*Real.pi/P)) ∧ P^2*(1-Real.cos (2*Real.pi/P)) ≤ 32 := by
  have hr : 0 < P := by linarith
  have ht := Real.pi_pos
  have bound (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ Real.pi/2) :
      2/Real.pi*z ≤ Real.sin z ∧ Real.sin z ≤ z :=
    ⟨Real.mul_le_sin hz hu,Real.sin_le hz⟩
  have h₁ := bound (2*Real.pi/P) (by positivity)
    ((div_le_iff₀ hr).mpr (by nlinarith))
  have h₂ := bound (Real.pi/P) (by positivity)
    ((div_le_iff₀ hr).mpr (by nlinarith))
  have h₃ : 4 ≤ P*Real.sin (2*Real.pi/P) := by
    convert mul_le_mul_of_nonneg_left h₁.1 hr.le using 1
    field_simp;norm_num
  have h₄ : P*Real.sin (2*Real.pi/P) ≤ 8 := by
    rw [mul_comm]; apply (le_div_iff₀ hr).mp
    exact h₁.2.trans ((div_le_div_iff_of_pos_right hr).mpr (by linarith [Real.pi_lt_four]))
  have h₅ : 2 ≤ P*Real.sin (Real.pi/P) := by
    convert mul_le_mul_of_nonneg_left h₂.1 hr.le using 1
    field_simp
  have h₆ : P*Real.sin (Real.pi/P) ≤ 4 := by
    rw [mul_comm]; apply (le_div_iff₀ hr).mp
    exact h₂.2.trans ((div_le_div_iff_of_pos_right hr).mpr Real.pi_lt_four.le)
  refine ⟨h₃,h₄,?_⟩
  rw [show 2*Real.pi/P = 2*(Real.pi/P) by ring,Real.cos_two_mul_eq_one_sub]
  constructor <;> nlinarith [sq_nonneg (P*Real.sin (Real.pi/P)-2)]

theorem nearby (hp : 8 ≤ P) (hα : (α:ℝ)=1/P)
    (hd : ‖M-turnLog α‖ ≤ 1/P^2) :
    |(exp M).re-Real.cos (2*Real.pi/P)| ≤ 2*‖M-turnLog α‖ ∧
    |(exp M).im-Real.sin (2*Real.pi/P)| ≤ 2*‖M-turnLog α‖ := by
  have ht : turnLog α = ((2*Real.pi/P:ℝ):ℂ)*I := by
    unfold turnLog
    rw [← ofReal_ratCast,hα];push_cast;ring
  have hh : ‖M-turnLog α‖ ≤ 1 := hd.trans (by rw [div_le_iff₀ (by nlinarith : 0 < P^2)];nlinarith)
  have he := norm_exp_sub_one_le hh
  have hx : ‖exp M-exp (turnLog α)‖ ≤ 2*‖M-turnLog α‖ := by
    rw [show exp M-exp (turnLog α)=(exp (M-turnLog α)-1)*exp (turnLog α) by
      rw [exp_sub,sub_mul,one_mul,div_mul_cancel₀ _ (exp_ne_zero _)],norm_mul,
      show ‖exp (turnLog α)‖ = 1 by rw [ht,norm_exp_ofReal_mul_I],mul_one]
    exact he
  have h₁ := (abs_re_le_norm _).trans hx
  have h₂ := (abs_im_le_norm _).trans hx
  rw [ht] at h₁ h₂ ⊢
  simp only [sub_re,sub_im,exp_re,exp_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,
    mul_zero,mul_one,sub_zero,add_zero,Real.exp_zero,one_mul] at h₁ h₂ ⊢
  exact ⟨h₁,h₂⟩

end LeanLibrary.FirstPhaseGeometry
