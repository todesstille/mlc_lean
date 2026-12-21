module

public import LeanLibrary.ComplexDynamics.PlaneExtension.Ambient

/-! Extend small Lipschitz displacements by an ambient homeomorphism. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PlaneExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {L : ℝ≥0}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

theorem solve (hf : LipschitzWith (1/2 : ℝ≥0) f) (y : ℂ) : ∃ x, x + f x = y := by
  have hh : ContractingWith (1/2 : ℝ≥0) (fun x => y-f x) := by
    refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x z
    rw [sub_sub_sub_cancel_left,norm_sub_rev (f z)]
    exact hf.norm_sub_le x z
  exact ⟨_,(eq_sub_iff_add_eq.mp hh.fixedPoint_isFixedPt.symm)⟩

theorem change (hf : LipschitzWith (1/2 : ℝ≥0) f)
    (h₀ : ∀ᶠ z in cobounded ℂ, f z = 0) :
    ∃ H, Ambient H ∧ ∀ z, H z = z + f z := by
  let g (x : ℂ) := x + f x
  have hb (x y : ℂ) : ‖g x - g y‖ ≤ 2*‖x-y‖ ∧ ‖x-y‖ ≤ 2*‖g x-g y‖ := by
    have hl := hf.norm_sub_le x y
    norm_num at hl
    have he : g x - g y = x-y+(f x-f y) := by unfold g;abel
    have h := norm_add_le (x-y) (f x-f y)
    have h' := norm_sub_le (g x-g y) (f x-f y)
    rw [he,add_sub_cancel_right] at h'
    rw [he]
    constructor <;> linarith [norm_nonneg (x-y)]
  have hi : Injective g := by
    intro x y he
    have h := (hb x y).2
    rw [he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let e := Equiv.ofBijective g ⟨hi,solve hf⟩
  have hg : LipschitzWith 2 e := lipschitzWith_iff_norm_sub_le.mpr fun x y => by
    rw [NNReal.coe_ofNat];exact (hb x y).1
  have hk : LipschitzWith 2 e.symm := lipschitzWith_iff_norm_sub_le.mpr fun x y => by
    have ht : ‖e.symm x - e.symm y‖ ≤ 2 * ‖e (e.symm x) - e (e.symm y)‖ := (hb _ _).2
    simpa using ht
  refine ⟨⟨e,hg.continuous,hk.continuous⟩,⟨⟨2,by norm_num,hg,hk⟩,?_⟩,fun _ => rfl⟩
  filter_upwards [h₀] with z hz
  change z+f z = z
  rw [hz,add_zero]

theorem extend_small (hf : LipschitzOnWith (1/4 : ℝ≥0) f K) :
    ∃ g, LipschitzWith (1/2 : ℝ≥0) g ∧ EqOn g f K := by
  have hr : LipschitzOnWith (1/4 : ℝ≥0) (fun x => (f x).re) K := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => ?_
    rw [Real.norm_eq_abs,← sub_re]
    exact (abs_re_le_norm _).trans (hf.norm_sub_le hx hy)
  have hi : LipschitzOnWith (1/4 : ℝ≥0) (fun x => (f x).im) K := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => ?_
    rw [Real.norm_eq_abs,← sub_im]
    exact (abs_im_le_norm _).trans (hf.norm_sub_le hx hy)
  obtain ⟨u,hu,heu⟩ := hr.extend_real
  obtain ⟨v,hv,hev⟩ := hi.extend_real
  refine ⟨fun z => ⟨u z,v z⟩,lipschitzWith_iff_norm_sub_le.mpr ?_,
    fun _ hz => Complex.ext (heu hz).symm (hev hz).symm⟩
  intro x y
  have hx := hu.norm_sub_le x y
  have hy := hv.norm_sub_le x y
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  norm_num at hx hy ⊢
  linarith

end LeanLibrary.PlaneExtension
