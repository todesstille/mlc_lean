module

public import LeanLibrary.ComplexDynamics.ExteriorBranch.Size

/-! Displacement in the projected coordinate and rotation near infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorBranch

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem tail_small (hφ : IsNormalizer φ) (ht : ‖t‖ ≤ 1/5) :
    ‖tail (normal φ) t‖ ≤ 9/4 := by
  have hn := normal_schlicht hφ
  have he := tail_variation hn (by norm_num : (0:ℝ) < 1/5) (by norm_num) ht
  norm_num at he
  linarith [tail_at_origin hn,norm_le_norm_sub_add (tail (normal φ) t) (tail (normal φ) 0)]

theorem displacement (hφ : IsNormalizer φ) (hu : u ∈ X) (ht : ‖label u‖ ≤ 1/5) :
    ‖project (step φ u) - exterior u‖ < 3 := by
  have he : project (step φ u) - exterior u =
      1.14*tail (normal φ) (label u) - 0.1*label u + 0.18 := by
    rw [projection _ hu,tail_eq (normal_schlicht hφ) (label_spec hu).1.1,
      ← (label_spec hu).2,J,div_eq_mul_inv]; ring
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add_left (norm_sub_le _ _) _) ?_
  rw [norm_mul,norm_mul]
  norm_num
  linarith [tail_small hφ ht]

theorem large_projection (hφ : IsNormalizer φ) (hu : u ∈ X)
    (hh : 20 ≤ ‖project (step φ u)‖) : ‖project (step φ u) - exterior u‖ < 3 := by
  apply displacement hφ hu
  nlinarith [(label_spec hu).1.2,(size hφ hu).2,
    mul_le_mul_of_nonneg_right hh (norm_nonneg (label u)),norm_nonneg (label u)]

theorem ratio_close (hφ : IsNormalizer φ) (hu : u ∈ X) (ht : ‖label u‖ ≤ 1/200) :
    ‖(ratio φ u)⁻¹ - 1‖ < 1/50 := by
  have he : (ratio φ u)⁻¹ - 1 = label u * tail (normal φ) (label u) := by
    rw [ratio,tail_eq (normal_schlicht hφ) (label_spec hu).1.1,inv_div,
      mul_sub,mul_inv_cancel₀ (label_spec hu).1.1,div_eq_mul_inv]
  rw [he,norm_mul]
  have hb := tail_small hφ (show ‖label u‖ ≤ 1/5 by linarith)
  exact lt_of_le_of_lt (mul_le_mul ht hb (norm_nonneg _) (by norm_num)) (by norm_num)

theorem sqrt_close (hz : z ∈ slitPlane) :
    ‖(Complex.sqrt z)⁻¹ - 1‖ ≤ ‖z⁻¹ - 1‖ := by
  have hp := (Complex.sqrt_re_pos_iff z).mpr hz
  have hn : Complex.sqrt z ≠ 0 := by intro h; simp [h] at hp
  have ht : 1 ≤ ‖(Complex.sqrt z)⁻¹ + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re,inv_re,one_re]; exact le_add_of_nonneg_left
      (div_nonneg hp.le (Complex.normSq_pos.mpr hn).le)
  calc
    _ ≤ ‖(Complex.sqrt z)⁻¹ - 1‖ * ‖(Complex.sqrt z)⁻¹ + 1‖ :=
      le_mul_of_one_le_right (norm_nonneg _) ht
    _ = _ := by
      rw [← norm_mul,mul_comm,← sq_sub_sq,inv_pow,Complex.sq_sqrt,one_pow]

theorem real_near (hφ : IsNormalizer φ) (hu : u ∈ X)
    (hh : 266 ≤ ‖project (step φ u)‖) : -(step φ u).re < ‖step φ u‖/50 := by
  have hp := (Complex.sqrt_re_pos_iff _).mpr (label_slit hu)
  have ht := (Complex.sqrt_re_pos_iff _).mpr (ratio_slit hφ hu)
  have hn : Complex.sqrt (ratio φ u) ≠ 0 := by intro h; simp [h] at ht
  have hb : 0 < (step φ u * (Complex.sqrt (ratio φ u))⁻¹).re := by
    rw [step,mul_inv_cancel_right₀ hn,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hp
  have hc := (sqrt_close (ratio_slit hφ hu)).trans_lt (ratio_close hφ hu (far hφ hu hh).le)
  have hd := mul_lt_mul_of_pos_left hc (norm_pos_iff.mpr (step_ne hφ hu))
  rw [← norm_mul,mul_sub,mul_one] at hd
  have he := (Complex.re_le_norm _).trans_lt hd
  rw [sub_re] at he
  linarith

end LeanLibrary.ExteriorBranch
