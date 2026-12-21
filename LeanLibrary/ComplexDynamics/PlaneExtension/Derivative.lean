module

public import LeanLibrary.ComplexDynamics.Surgery.Plane
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
public import TauCeti.LinearAlgebra.Complex.Determinant

/-! Quasiconformal control from global metric bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PlaneExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {L : ℝ≥0}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

theorem lower (hd : HasFDerivAt f A x)
    (hi : ∀ a b, ‖a-b‖ ≤ (L:ℝ)*‖f a-f b‖) (v : ℂ) :
    ‖v‖ ≤ (L:ℝ) * ‖A v‖ := by
  have ht := ((hd.hasLineDerivAt v).tendsto_slope_zero.norm).const_mul (L:ℝ)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hn
  change t ≠ (0:ℝ) at hn
  have h := hi (x+t • v) x
  rw [add_sub_cancel_left,norm_smul] at h
  rw [norm_smul,norm_inv,mul_left_comm,← div_eq_inv_mul]
  exact (le_div_iff₀' (norm_pos_iff.mpr hn)).mpr h

/-- Eliminate the component along A(1) from A(i). This gives a sharp
two-dimensional co-norm estimate without a choice of singular vectors. -/
theorem determinant_bound (h : ∀ v, ‖v‖ ≤ (L:ℝ)*‖A v‖) :
    1 ≤ (L:ℝ)^2 * |A.det| := by
  let c := (A 1).re * (A I).re + (A 1).im * (A I).im
  let v : ℂ := ‖A 1‖^2 • I - c • (1:ℂ)
  have he : A v = A.det • (I * A 1) := by
    unfold v c
    rw [map_sub,map_smul,map_smul,ContinuousLinearMap.det,LinearMap.det_complex,Complex.sq_norm]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hx : ‖A 1‖^2 ≤ ‖v‖ := by
    have he' : v.im = ‖A 1‖^2 := by
      rw [show v = _ from (rfl : v = ‖A 1‖^2 • I - c • (1:ℂ)),sub_im,smul_im,smul_im]
      simp
    exact he' ▸ im_le_norm v
  have hh := hx.trans (h v)
  rw [he,norm_smul,Real.norm_eq_abs,norm_mul,norm_I,one_mul,← mul_assoc,sq] at hh
  have h₁ := h 1
  rw [norm_one] at h₁
  have hp : 0 < ‖A 1‖ := by
    by_contra! h₀
    nlinarith [L.coe_nonneg]
  have hb := le_of_mul_le_mul_right hh hp
  convert h₁.trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg) using 1
  ring

theorem distortion (hd : HasFDerivAt f A x) (hh : LipschitzWith L f)
    (hi : ∀ a b, ‖a-b‖ ≤ (L:ℝ)*‖f a-f b‖) :
    ‖A‖ ^ 2 ≤ (L:ℝ)^4 * |A.det| := by
  have hb : ‖A‖ ≤ (L:ℝ) := hd.le_of_lipschitz hh
  have hl := determinant_bound (lower hd hi)
  calc
    _ ≤ (L:ℝ)^2 := by gcongr
    _ ≤ (L:ℝ)^2 * ((L:ℝ)^2 * |A.det|) := le_mul_of_one_le_right (sq_nonneg _) hl
    _ = _ := by ring

end LeanLibrary.PlaneExtension
