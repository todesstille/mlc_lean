module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Strict

/-! CuspSeparation — Charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

/-- A common bounded logarithm on one level, with no restriction on
how its branch is related to the preceding or following level. -/
structure Chart (S : Set ℂ) (F L : ℂ → ℂ) (B : ℝ) : Prop where
  cont : ContinuousOn L S
  value : ∀ t ∈ S, Complex.exp (L t) = 2 * F t
  half : ∀ t ∈ S, 0 ≤ (L t).re
  bound : ∀ t ∈ S, ‖L t‖ ≤ B

variable {F L G M : ℂ → ℂ}

theorem chart (hf : ContinuousOn F S)
    (hh : ∀ t ∈ S, 1 ≤ ‖2 * F t‖ ∧ ‖2*F t‖ ≤ B)
    (hu : ‖u‖ = 1) (ha : ∀ t ∈ S, 0 ≤ (u*(2*F t)).re) :
    ∃ L, Chart S F L (B+2*Real.pi) := by
  let Z (t : ℂ) := u*(2*F t)
  have he (t : ℂ) : ‖Z t‖ = ‖2*F t‖ := by unfold Z;rw [norm_mul,hu,one_mul]
  have hs (t) (ht : t ∈ S) : Z t ∈ slitPlane := by
    refine mem_slitPlane_iff.mpr (or_iff_not_imp_right.mpr ?_)
    intro hn
    have hz : (Z t).im = 0 := not_ne_iff.mp hn
    have hh' : 1 ≤ ‖Z t‖ := (he t).symm ▸ (hh t ht).1
    rw [← abs_re_eq_norm.mpr hz,abs_of_nonneg (ha t ht)] at hh'
    exact zero_lt_one.trans_le hh'
  have hn := norm_pos_iff.mp (by simp [hu] : 0 < ‖u‖)
  refine ⟨fun t => Complex.log (Z t)-Complex.log u,
    ((continuousOn_const.mul (continuousOn_const.mul hf)).clog hs).sub continuousOn_const,?_,?_,?_⟩
  · intro t ht
    rw [Complex.exp_sub,Complex.exp_log (slitPlane_ne_zero (hs t ht)),Complex.exp_log hn]
    exact mul_div_cancel_left₀ _ hn
  · intro t ht
    rw [sub_re,Complex.log_re,Complex.log_re,hu,Real.log_one,sub_zero,he]
    exact Real.log_nonneg (hh t ht).1
  intro t ht
  apply (norm_sub_le _ _).trans
  have hb (v : ℂ) (hv : 1 ≤ ‖v‖) : ‖Complex.log v‖ ≤ Real.log ‖v‖ + Real.pi := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hv)]
    exact add_le_add le_rfl (abs_arg_le_pi v)
  have h₁ := hb u hu.ge
  rw [hu,Real.log_one] at h₁
  have h₂ := hb (Z t) (by rw [he];exact (hh t ht).1)
  rw [he] at h₂
  linarith [(hh t ht).2,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hh t ht).1)]

theorem half_chart (hf : ContinuousOn F S)
    (hh : ∀ t ∈ S, 1 ≤ ‖2 * F t‖ ∧ ‖2*F t‖ ≤ B)
    (ha : (∀ t ∈ S, 0 ≤ (F t).im) ∨ ∀ t ∈ S, (F t).im ≤ 0) :
    ∃ L, Chart S F L (B+2*Real.pi) := by
  rcases ha with ha|ha
  · apply chart hf hh (show ‖-I‖ = 1 by simp)
    intro t ht
    simp [mul_re,mul_im]
    exact ha t ht
  apply chart hf hh norm_I
  intro t ht
  simp [mul_re,mul_im]
  linarith [ha t ht]

end LeanLibrary.CuspSeparation
