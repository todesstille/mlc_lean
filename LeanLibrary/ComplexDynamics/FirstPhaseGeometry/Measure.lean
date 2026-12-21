module

public import LeanLibrary.ComplexDynamics.FirstPhaseGeometry.Rotation

/-! FirstPhaseGeometry — Measure. -/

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

structure Measure (a : ℂ) (P : ℝ) : Prop where
  lower : 1 ≤ P*(-a.im)
  upper : P*(-a.im) ≤ 5
  inner : 6 ≤ P^2*(2*a.re-1)
  outer : P^2*(2*a.re-1) ≤ 34

theorem measure (hp : 8 ≤ P) (hα : (α:ℝ)=1/P)
    (hd : ‖M-turnLog α‖ ≤ 1/P^2) (he : exp M = 2*(1-a)) : Measure a P := by
  obtain ⟨hl,hu,hi,hb⟩ := trig hp
  obtain ⟨h₁,h₂⟩ := nearby hp hα hd
  rw [he,mul_re,re_ofNat,im_ofNat,sub_re,one_re] at h₁
  rw [he,mul_im,re_ofNat,im_ofNat,sub_im,one_im] at h₂
  have hh := (le_div_iff₀ (show 0<P^2 by nlinarith)).mp hd
  have hs : P*‖M-turnLog α‖ ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ P^2-P by nlinarith) (norm_nonneg (M-turnLog α))]
  have H := mul_le_mul_of_nonneg_left h₁ (sq_nonneg P)
  have J := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ P by linarith)
  rw [← abs_of_nonneg (sq_nonneg P),← abs_mul,abs_of_nonneg (sq_nonneg P)] at H
  rw [← abs_of_nonneg (show 0 ≤ P by linarith),← abs_mul,abs_of_nonneg (show 0 ≤ P by linarith)] at J
  constructor <;> linarith [(abs_le.mp H).1,(abs_le.mp H).2,(abs_le.mp J).1,(abs_le.mp J).2]

theorem real_error (hp : 8 ≤ P) (hα : (α:ℝ)=1/P)
    (hd : ‖M-turnLog α‖ ≤ 1/P^2) (he : exp M = 2*(1-a)) :
    |a.re-1/2-Real.pi^2/P^2| ≤ ‖M-turnLog α‖+128/P^4 := by
  have h₁ := (nearby hp hα hd).1
  rw [he,mul_re,re_ofNat,im_ofNat,sub_re,one_re] at h₁
  have ht := Real.pi_pos
  have hr : 0 < P := by linarith
  have hm : 0 ≤ 2*Real.pi/P := by positivity
  have hh := Real.cos_bound (x := 2*Real.pi/P)
    (by rw [abs_of_nonneg hm,div_le_iff₀ hr]; linarith [Real.pi_lt_four])
  rw [abs_of_nonneg hm] at hh
  have hx : (2*Real.pi/P)^4*(5/96) ≤ 256/P^4 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
    have hu := pow_le_pow_left₀ (show 0 ≤ 2*Real.pi by positivity)
      (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four]) 4
    linarith
  have hf : (2*Real.pi/P)^2/2 = 2*(Real.pi^2/P^2) := by rw [div_pow];ring
  rw [hf] at hh
  rw [show (128:ℝ)/P^4 = (256/P^4)/2 by ring]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp (hh.trans hx)).1,(abs_le.mp (hh.trans hx)).2]

end LeanLibrary.FirstPhaseGeometry
