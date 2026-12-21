module

public import LeanLibrary.ComplexDynamics.RealPassage.Step

/-! RealPassage — Telescope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

theorem angle_part (hb : 0 < b) (hx : -(1:ℝ)/2 ≤ x) :
    1/(1+x) - 8*b^2 ≤ arctan (b/(1+x)) / b ∧
    arctan (b/(1+x)) / b ≤ 1/(1+x) := by
  have hp : 0 < 1+x := by linarith
  have hs : 0 < b/(1+x) := by positivity
  have he : b/(1+x)/b = 1/(1+x) := by field_simp
  constructor
  · have h₀ : (1:ℝ)/8 ≤ (1+x)*((1+x)^2+b^2) := by
      have hh : (1:ℝ)/2 ≤ 1+x := by linarith
      calc
        _ = (1/2:ℝ)*((1/2:ℝ)^2+0) := by norm_num
        _ ≤ _ := by gcongr; exact sq_nonneg b
    have hu := div_le_div_of_nonneg_right (arctan_floor hs.le) hb.le
    apply le_trans _ hu
    rw [show b/(1+x)/(1+(b/(1+x))^2)/b =
      1/(1+x) - b^2/((1+x)*((1+x)^2+b^2)) by field_simp;ring]
    apply sub_le_sub_left
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₀ (sq_nonneg b)]
  exact (div_le_div_of_nonneg_right (arctan_le_self hs.le) hb.le).trans he.le

theorem error (hb : 0 < b) (hx : -(1:ℝ)/2 ≤ x) :
    |time b (advance b x) - time b x - 1| ≤ 8 * (advance b x - x) := by
  have hp : 0 < 1+x := by linarith
  rw [step hb hp,advance]
  obtain ⟨hl,hu⟩ := angle_part hb hx
  obtain ⟨hl',hu'⟩ := log_part hb hp
  have he : 1/(1+x)+x/(1+x) = 1 := by rw [← add_div,div_self hp.ne']
  have hf : 1/(1+x) + x ≤ 1 + 2*x^2 := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  exact abs_le.mpr ⟨by linarith [sq_nonneg x],by linarith [sq_nonneg x,sq_nonneg b]⟩

theorem increases (b x : ℝ) : x ≤ advance b x :=
  le_add_of_nonneg_right (by positivity : 0 ≤ x^2+b^2)

theorem passage (hb : 0 < b) (hx : -(1:ℝ)/2 ≤ x) (n : ℕ) :
    x ≤ (advance b)^[n] x ∧
    |time b ((advance b)^[n] x) - time b x - n| ≤ 8 * ((advance b)^[n] x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ]
    refine ⟨ih.1.trans (increases _ _),?_⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp ih.2
    obtain ⟨h₃,h₄⟩ := abs_le.mp (error hb (hx.trans ih.1))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanLibrary.RealPassage
