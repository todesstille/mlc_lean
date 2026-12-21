module

public import LeanLibrary.ComplexDynamics.TransitSlit.Cone

/-! TransitSlit — Slit. -/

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

/-- The excluded slit is β z ∈ i ℝ₊. For the perturbed fixed point s
only the direction of i s β matters. -/
theorem avoids_slit (he : 0 < ε) (hl : ε ≤ 1) (ha : 0 < a.re)
    (hi : |a.im| ≤ ε/4*a.re) (hw : corridor ε a w)
    (hs : 0 < (I*s*β).re) (ht : |(I*s*β).im| ≤ ε/2*(I*s*β).re)
    (hr : 0 < r) : β*tau a s w ≠ (r:ℂ)*I := by
  intro h
  have hn : 1-factor a w ≠ 0 := by
    intro hz
    rw [tau,hz,div_zero,mul_zero] at h
    exact (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero) h.symm
  rw [tau,← mul_div_assoc,div_eq_iff hn] at h
  have hh : I*s*β = (factor a w-1)*(r:ℂ) := by
    rw [show I*s*β = (β*s)*I by ring,h]
    linear_combination ((1-factor a w)*r) * I_sq
  rw [hh, re_mul_ofReal,sub_re,one_re] at hs
  rw [hh,im_mul_ofReal,re_mul_ofReal,sub_re,sub_im,one_im,one_re,sub_zero,
    abs_mul,abs_of_pos hr,← mul_assoc] at ht
  have hz : 1 < (factor a w).re := sub_pos.mp (pos_of_mul_pos_left hs hr.le)
  exact (avoids_sector he hl ha hi hw hz).not_ge ((mul_le_mul_iff_left₀ hr).mp ht)

theorem forward_add (he : 0 < ε) (hl : ε ≤ 1) (hw : forward ε w)
    (hv : ‖v-1‖ ≤ 1/4) : forward ε (w+v) := by
  have hi := (abs_im_le_norm (v-1)).trans hv
  have hr := (abs_re_le_norm (v-1)).trans hv
  rw [sub_im,one_im,sub_zero] at hi
  rw [sub_re,one_re] at hr
  unfold forward at *
  rw [add_im,add_re]
  have hb : ε*|v.im| ≤ 1/4 := by nlinarith [abs_nonneg v.im]
  linarith [(abs_le.mp hr).1,mul_le_mul_of_nonneg_left (abs_add_le w.im v.im) he.le]

theorem passage {W : ℕ → ℂ} (he : 0 < ε) (hl : ε ≤ 1)
    (h₁ : forward ε (W 0)) (h₂ : forward ε (a⁻¹-W n))
    (hf : ∀ i < n, ‖W (i+1)-W i-1‖ ≤ 1/4) :
    ∀ j ≤ n, corridor ε a (W j) := by
  intro j hj
  constructor
  · induction j with
    | zero => exact h₁
    | succ j ih =>
      simpa using forward_add he hl (ih (by omega)) (hf j hj)
  induction hj using Nat.decreasingInduction with
  | self => exact h₂
  | of_succ j hj ih =>
    have hh := forward_add he hl ih (hf j hj)
    rwa [show a⁻¹-W (j+1)+(W (j+1)-W j) = a⁻¹-W j by ring] at hh

end LeanLibrary.TransitSlit
