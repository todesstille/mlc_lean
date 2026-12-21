module

public import LeanLibrary.ComplexDynamics.LiftBounds.Result
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A bounded solution operator for the additive jump across a vertical seam.
The kernel is periodic. Its derivative has an integrable majorant independent
of height, including at the two ends of the cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t : ℝ} {g : ℂ → ℂ}

/-- Unit shift in the Fatou coordinate is a period of the kernel. -/
def kernel (z : ℂ) : ℂ := (turn z - 1)⁻¹

def decay (t : ℝ) : ℝ := Real.exp (-|t|)

theorem decay_pos (t : ℝ) : 0 < decay t := Real.exp_pos _

theorem decay_integrable : Integrable decay := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    exact fun x hx => by simp [decay,abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    exact fun x hx => by simp [decay,abs_of_pos (show 0 < x from hx)]

theorem decay_translate (a b : ℝ) : decay (a-b) ≤ Real.exp |b| * decay a := by
  rw [decay,decay,← Real.exp_add,Real.exp_le_exp]
  linarith [abs_sub_abs_le_abs_sub a b]

theorem turn_norm (z : ℂ) : ‖turn z‖ = Real.exp (-(2 * Real.pi) * z.im) := by
  simp [turn,kappa,Complex.norm_exp]

theorem turn_one_iff : turn z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [turn,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_comm (n:ℂ)]
  exact mul_right_inj' kappa_size.2.2

theorem turn_shift (z : ℂ) : turn (z+1) = turn z := by
  have hn : turn 1 = 1 := turn_one_iff.mpr ⟨1,by simp⟩
  rw [turn,mul_add,Complex.exp_add,← turn,← turn,hn,mul_one]

theorem kernel_shift (z : ℂ) : kernel (z+1) = kernel z := by rw [kernel,turn_shift,kernel]

theorem turn_ne (hl : -1 < z.re) (hu : z.re < 1) (hz : z ≠ 0) : turn z ≠ 1 := by
  intro h
  obtain ⟨n,rfl⟩ := turn_one_iff.mp h
  simp only [intCast_re] at hl hu
  have h₁ : -1 < n := by exact_mod_cast hl
  have h₂ : n < 1 := by exact_mod_cast hu
  exact hz (by rw [show n = 0 by omega,Int.cast_zero])

theorem turn_deriv (z : ℂ) : HasDerivAt turn (kappa * turn z) z := by
  simpa only [turn,mul_one,mul_comm (Complex.exp _) kappa] using! ((hasDerivAt_id' z).const_mul kappa).cexp

theorem kernel_deriv (hz : turn z ≠ 1) :
    HasDerivAt kernel (-(kappa * turn z) / (turn z - 1)^2) z :=
  ((turn_deriv z).sub_const 1).inv (sub_ne_zero.mpr hz)

theorem unit_distance (z : ℂ) : ‖turn (z.re:ℂ) - 1‖ ≤ 2 * ‖turn z - 1‖ := by
  have hh : turn z = ‖turn z‖ * turn (z.re:ℂ) := by
    rw [turn_norm,Complex.ofReal_exp,turn,turn,← Complex.exp_add]
    congr 1
    simp only [kappa,ofReal_mul,ofReal_neg,ofReal_ofNat]
    apply Complex.ext <;> simp
  have he : ‖turn (z.re:ℂ)‖ = 1 := by simp [turn_norm]
  have hi : ‖turn (z.re:ℂ) - turn z‖ ≤ ‖turn z - 1‖ := by
    conv_lhs => rhs; rhs; rw [hh]
    rw [← one_sub_mul,norm_mul,he,mul_one,← ofReal_one,← ofReal_sub,norm_real,
      Real.norm_eq_abs,abs_sub_comm,ofReal_one]
    simpa only [norm_one] using abs_norm_sub_norm_le (turn z) 1
  linarith [norm_sub_le_norm_sub_add_norm_sub (turn (z.re:ℂ)) (turn z) 1]

/-- The factor on either side of the seam stays uniformly away from one.
The same constant bounds the inverse factor by reflecting the input. -/
theorem denominator_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1/16 ≤ |z.re| → |z.re| ≤ 15/16 →
      ‖kernel z‖ ≤ B ∧ ‖turn z‖ * ‖kernel z‖ ≤ B := by
  let S := (fun x : ℝ => |x|) ⁻¹' Icc (1/16) (15/16)
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := -(15/16:ℝ)) (b := 15/16)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_abs) ?_
    exact fun _ hx => abs_le.mp hx.2
  have hn : S.Nonempty := ⟨1/2, by norm_num [S]⟩
  have hcont : Continuous fun x : ℝ => ‖turn (x:ℂ) - 1‖ := by unfold turn; fun_prop
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
  have hpos : 0 < ‖turn (x:ℂ) - 1‖ := by
    change 1/16 ≤ |x| ∧ |x| ≤ 15/16 at hx
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    have := abs_le.mp hx.2
    exact turn_ne (by simp; linarith) (by simp; linarith) (by simp; exact abs_pos.mp (by linarith))
  let B := (‖turn (x:ℂ) - 1‖ / 2)⁻¹
  have aux (w : ℂ) (hs : 1/16 ≤ |w.re|) (ht : |w.re| ≤ 15/16) : ‖kernel w‖ ≤ B := by
    have hl : ‖turn (x:ℂ) - 1‖ ≤ ‖turn (w.re:ℂ) - 1‖ := hmin ⟨hs,ht⟩
    rw [kernel,norm_inv]
    exact inv_anti₀ (by positivity : 0 < ‖turn (x:ℂ) - 1‖ / 2)
      (by linarith [unit_distance w] : ‖turn (x:ℂ) - 1‖ / 2 ≤ ‖turn w - 1‖)
  refine ⟨B, by unfold B; positivity,fun w hs ht => ⟨aux w hs ht,?_⟩⟩
  have he : kernel (-w) = -(turn w * kernel w) := by
    have hw : turn w ≠ 0 := Complex.exp_ne_zero _
    have hw' : turn w ≠ 1 := turn_ne (by linarith [(abs_le.mp ht).1])
      (by linarith [(abs_le.mp ht).2]) (by intro h; rw [h] at hs; norm_num at hs)
    have hne := sub_ne_zero.mpr hw'
    rw [kernel,kernel,show turn (-w) = (turn w)⁻¹ by simp [turn,Complex.exp_neg]]
    field_simp
    ring
  rw [← norm_mul,← norm_neg,← he]
  exact aux _ (by simpa using hs) (by simpa using ht)

theorem kernel_smooth (h : 0 < |z.re|) (h' : |z.re| < 1) :
    DifferentiableAt ℂ kernel z :=
  (kernel_deriv (turn_ne (abs_lt.mp h').1 (abs_lt.mp h').2
    (by rintro rfl; simp at h))).differentiableAt

theorem kernel_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1/16 ≤ |z.re| → |z.re| ≤ 15/16 →
      ‖deriv kernel z‖ ≤ B * decay z.im := by
  obtain ⟨C,hC,h⟩ := denominator_bound
  refine ⟨‖kappa‖ * C^2,mul_pos (by linarith [kappa_size.1]) (by positivity),fun z hl hu => ?_⟩
  have hn := turn_ne (by linarith [(abs_le.mp hu).1]) (by linarith [(abs_le.mp hu).2])
    (by rintro rfl; norm_num at hl)
  obtain ⟨h₁,h₂⟩ := h z hl hu
  rw [(kernel_deriv hn).deriv,norm_div,norm_neg,norm_mul,norm_pow,div_eq_mul_inv,
    ← inv_pow,← norm_inv,← kernel, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  rcases le_total 0 z.im with hp|hp
  · have hh : ‖turn z‖ ≤ decay z.im := by
      rw [turn_norm,decay,Real.exp_le_exp,abs_of_nonneg hp]
      nlinarith
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hh (norm_nonneg _) (sq_nonneg _)
  have hh : ‖turn z‖⁻¹ ≤ decay z.im := by
    rw [turn_norm,← Real.exp_neg,decay,Real.exp_le_exp,abs_of_nonpos hp]
    nlinarith
  have hpos : ‖turn z‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  calc
    _ = (‖turn z‖ * ‖kernel z‖)^2 * ‖turn z‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) hh (by positivity) (sq_nonneg _)

end LeanLibrary.AbelSeam
