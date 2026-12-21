module

public import LeanLibrary.ComplexDynamics.RepellingDomain.Separation

/-! Quantitative separation from ±1 on the prescribed annulus of values. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingDomain

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

private theorem upper_ratio {A B r : ℝ} (ha : 0 < A) (ha' : A ≤ 4/9)
    (hb : A+4 ≤ B) (hr : r ≤ 5/3) : 266*(r*A^2) < B^3 := by
  have hh := pow_le_pow_left₀ ha.le ha' 2
  have hm := mul_le_mul_of_nonneg_right ha' ha.le
  have hl := pow_le_pow_left₀ (by linarith : 0 ≤ A+4) hb 3
  linarith [pow_pos ha 3,mul_le_mul_of_nonneg_right hr (sq_nonneg A)]

private theorem lower_ratio {A B r : ℝ} (hb : 0 < B) (hb' : B ≤ 1.13^2)
    (ha : B+4 ≤ A) (hr : 0 ≤ r) (hr' : 1+B ≤ r^2) :
    20*B^3 < r*A^2 := by
  have h1 : 1.174*B ≤ r := by
    have hh := mul_le_mul_of_nonneg_right hb' hb.le
    nlinarith
  have h2 : 4.132*B ≤ A := by linarith
  have ht := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (sq_nonneg _) hr
  linarith [pow_pos hb 3]

theorem separated.above (hz : separated z) (hu : ‖z-1‖^2 ≤ 4/9) : 266 < ‖Q z‖ := by
  have hr := hz.right (by linarith)
  have hn := (re_le_norm (z-1))
  rw [sub_re,one_re] at hn
  have hm : 0 < ‖z-1‖ := by linarith
  have hl : ‖z‖ ≤ 5/3 := by
    have hh := norm_le_norm_sub_add z 1
    rw [norm_one] at hh
    nlinarith
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (norm_nonneg z) (sq_nonneg (‖z-1‖^2)))
  rw [hz.norm_Q]
  exact upper_ratio (sq_pos_of_pos hm) hu (by rw [norm2_add,norm2_sub];linarith) hl

theorem separated.below (hz : separated z) (hu : ‖z+1‖^2 ≤ 1.13^2) : ‖Q z‖ < 1/20 := by
  have hr := hz.left (by linarith)
  have hn := (neg_le_abs (z+1).re).trans (abs_re_le_norm _)
  rw [add_re,one_re] at hn
  have hm : 0 < ‖z+1‖ := by linarith
  have hh := lower_ratio (A := ‖z-1‖^2) (sq_pos_of_pos hm) hu
    (by rw [norm2_add,norm2_sub];linarith) (norm_nonneg z) (by rw [norm2_add];linarith)
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (norm_nonneg z) (sq_nonneg (‖z-1‖^2)))
  rw [hz.norm_Q]
  linarith

end LeanLibrary.RepellingDomain
