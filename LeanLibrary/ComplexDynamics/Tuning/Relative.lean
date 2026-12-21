module

public import LeanLibrary.ComplexDynamics.Tuning.Control
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion

/-! Uniform comparison with the distance to an omitted value, after factorization. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

theorem conformal_omit (hf : DifferentiableOn ℂ f (ball x r)) (hi : Injective f)
    (hy : y ∉ ball x r) (hr : 0 < r) (hz : ‖z-x‖ < r/64) :
    ‖f z - f x‖ < ‖f y - f x‖ / 2 := by
  let g (w : ℂ) := f (zoom x r w)
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : MapsTo (zoom x r) (ball 0 1) (ball x r) := by
    intro w hw
    rw [mem_ball,dist_eq_norm,zoom,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hw)
  have hg : DifferentiableOn ℂ g (ball 0 1) := hf.comp (by unfold zoom; fun_prop) hm
  have hj : Injective g := hi.comp (zoom_injective _ hn)
  have h0 := mem_ball_self (x:=(0:ℂ)) one_pos
  have hD := (exists_injOn_nhds_iff_deriv_ne_zero
    (hg.analyticOnNhd isOpen_ball _ h0)).mp ⟨univ,univ_mem,hj.injOn⟩
  let j (w : ℂ) := (g w - g 0) / deriv g 0
  have hsch : IsSchlicht j := by
    refine isSchlicht_iff.mpr ⟨(hg.sub_const _).div_const _,fun _ _ _ _ he =>
      hj (sub_left_inj.mp ((div_left_inj₀ hD).mp he)),by simp [j],?_⟩
    exact (((hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const
      (g 0)).div_const _).deriv.trans (div_self hD)
  have h₁ := one_fourth_le_norm_of_notMem_image_of_isSchlicht
    (w:=(f y - g 0)/deriv g 0) hsch (by
      rintro ⟨w,hw,he⟩
      have hh := hi (show f (zoom x r w) = f y from sub_left_inj.mp ((div_left_inj₀ hD).mp he))
      exact hy (hh ▸ hm hw))
  let t := (z-x)/(r:ℂ)
  have ht : ‖t‖ < 1 / 64 := by
    unfold t
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_iff₀ hr]
    linarith
  have h₂ := (norm_bounds_of_isSchlicht hsch
    (mem_ball_zero_iff.mpr (show ‖t‖ < 1 by linarith))).2
  have h₃ : ‖j t‖ < 1 / 8 := by
    apply h₂.trans_lt
    rw [div_lt_iff₀ (by nlinarith : 0 < (1 - ‖t‖)^2)]
    nlinarith [sq_nonneg ‖t‖]
  have h₄ : ‖j t‖ < ‖(f y - g 0)/deriv g 0‖/2 := by linarith
  have hgt : g t = f z := by simp [g,zoom,t,mul_div_cancel₀ _ hn]
  have hg0 : g 0 = f x := by simp [g,zoom]
  unfold j at h₄
  rw [hgt,hg0,norm_div,norm_div,div_right_comm] at h₄
  exact (div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hD)).mp h₄

/-- Weak quasisymmetry on the whole plane, with a single scale ratio.
No information about the particular dynamical conjugacy is used. -/
theorem relative_uniform (hC : 1 ≤ C) :
    ∃ δ > 0, ∀ {H : ℂ ≃ₜ ℂ}, PlaneQC H →
      (∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H) → ∀ x y z : ℂ, ‖z-x‖ < δ * ‖y-x‖ → ‖H z-H x‖ < ‖H y-H x‖/2 := by
  obtain ⟨k,hk,hf⟩ := factor_uniform hC
  obtain ⟨ρ,hρ,hi⟩ := uniform_inner hk
  obtain ⟨δ,hδ,hu⟩ := uniform_control hk 1 (isCompact_singleton (x:=(0:ℂ)))
    (show 0 < ρ/64 by positivity)
  refine ⟨δ,hδ,fun {H} h hb x y z hz => ?_⟩
  have hn : y-x ≠ 0 := by intro he; rw [he,norm_zero,mul_zero] at hz; exact (norm_nonneg _).not_gt hz
  obtain ⟨G,μ,p,u,v,d,hp,hG,hd⟩ := hf h hb x _ hn
  let t := (z-x)/(y-x)
  have ht : ‖t - 0‖ < δ := by
    rw [sub_zero,norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hn)).mpr hz
  have he := hi d hp hG
  have hh : G 1 ∉ ball (G 0) ρ := by
    intro h'
    have h1 := G.injective.mem_set_image.mp (he h')
    simp at h1
  have hs := conformal_omit (hd.mono he)
    ((H.injective.comp (zoom_injective x hn)).comp G.symm.injective)
    hh hρ (hu d hp hG 0 rfl t ht)
  simpa [zoom,t,mul_div_cancel₀ _ hn] using hs

theorem relative_control (h : PlaneQC H) :
    ∃ δ > 0, ∀ x y z : ℂ, ‖z-x‖ < δ * ‖y-x‖ → ‖H z-H x‖ < ‖H y-H x‖/2 := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨_,hd,hf⟩ := relative_uniform hC
  exact ⟨_,hd,hf h (fun K hK => (hb K hK).1)⟩

end LeanLibrary.Tuning
