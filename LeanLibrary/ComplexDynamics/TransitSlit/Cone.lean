module

public import LeanLibrary.ComplexDynamics.TransitSlit.Logarithm

/-! TransitSlit — Cone. -/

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

def forward (ε : ℝ) (w : ℂ) : Prop := ε * |w.im| < w.re

def corridor (ε : ℝ) (a w : ℂ) : Prop := forward ε w ∧ forward ε (a⁻¹-w)

theorem tilted (he : 0 < ε) (hl : ε ≤ 1) (ha : 0 < a.re) (hi : |a.im| ≤ ε/4*a.re)
    (hw : forward ε w) : forward (ε/2) (a*w) := by
  unfold forward at *
  have hp := (mul_nonneg he.le (abs_nonneg w.im)).trans_lt hw
  have hh := mul_lt_mul_of_pos_left hw ha
  have hb := mul_le_mul_of_nonneg_right hi (abs_nonneg w.im)
  have hc : ε/2 * |a.im| ≤ a.re/8 := by
    have hu : |a.im| ≤ a.re/4 := hi.trans (by nlinarith)
    nlinarith [abs_nonneg a.im]
  have hs := abs_add_le (a.re*w.im) (a.im*w.re)
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hp] at hs
  rw [mul_re,mul_im]
  have hd := le_abs_self (a.im*w.im)
  rw [abs_mul] at hd
  linarith [mul_pos ha hp,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ε/2),
    mul_le_mul_of_nonneg_right hc hp.le]

theorem excludes_integer (he : 0 < ε) (hl : ε ≤ 1) (ha : 0 < a.re)
    (hi : |a.im| ≤ ε/4*a.re) (hw : corridor ε a w) (k : ℤ) :
    ε/2*|(a*w).im| < |(a*w).re-k| := by
  have h₁ := tilted he hl ha hi hw.1
  have h₂ := tilted he hl ha hi hw.2
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  unfold forward at h₁ h₂
  rw [mul_sub,mul_inv_cancel₀ hn,sub_re,sub_im,one_re,one_im,zero_sub,abs_neg] at h₂
  rcases le_or_gt k 0 with hk|hk
  · have hh : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    linarith [le_abs_self ((a*w).re-k)]
  have hh : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  linarith [neg_le_abs ((a*w).re-k)]

/-- A forbidden sector, uniform over the entire flight and all distances
from the origin. -/
theorem avoids_sector (he : 0 < ε) (hl : ε ≤ 1) (ha : 0 < a.re)
    (hi : |a.im| ≤ ε/4*a.re) (hw : corridor ε a w) (hr : 1 < (factor a w).re) :
    ε/2 * ((factor a w).re-1) < |(factor a w).im| := by
  by_contra! h
  obtain ⟨k,hk⟩ := integer_cone (by positivity) hr h
  exact (excludes_integer he hl ha hi hw k).not_ge hk

end LeanLibrary.TransitSlit
