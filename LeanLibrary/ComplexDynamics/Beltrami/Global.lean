module

public import LeanLibrary.ComplexDynamics.Beltrami.Logarithm
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Topology.Covering.Proper
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The smooth principal map and global invertibility by proper lifting. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem proper_normalized (hc : Continuous F)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) : IsProperMap F := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hc,?_⟩
  rw [← cobounded_eq_cocompact]
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (M+1)),
    ht.eventually (ball_mem_nhds _ zero_lt_one)] with z hz h
  have hh : ‖z - F z‖ < 1 := by rw [norm_sub_rev]; exact mem_ball_zero_iff.mp h
  linarith [norm_le_norm_sub_add z (F z)]

theorem global_inverse (hl : IsLocalHomeomorph F)
    (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0)) :
    ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = F := by
  have h := hl.isCoveringMap_of_isProperMap (proper_normalized hl.continuous ht)
  obtain ⟨G,⟨h0,he⟩,_⟩ := h.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) (F 0) 0 rfl
  have hh := h.eq_of_comp_eq (G.continuous.comp hl.continuous) continuous_id
    (by rw [← comp_assoc,he]; rfl) 0 h0
  exact ⟨⟨⟨F,G,congrFun hh,congrFun he⟩,hl.continuous,G.continuous⟩,rfl⟩

theorem parts_invertible {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = wirtingerPartsCLM a b := by
  let T := wirtingerPartsCLM a b
  have hh : T.toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    change wirtingerPartsCLM a b z = 0 at hz
    rw [wirtingerPartsCLM_apply,smul_eq_mul,smul_eq_mul] at hz
    have he := congrArg norm (eq_neg_of_add_eq_zero_left hz)
    rw [norm_mul,norm_neg,norm_mul,Complex.norm_conj] at he
    by_contra hn
    exact (mul_lt_mul_of_pos_left h (norm_pos_iff.mpr hn)).ne he.symm
  have hi := LinearMap.ker_eq_bot.mp hh
  exact ⟨ContinuousLinearEquiv.ofBijective T hh (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp hi)),rfl⟩

theorem local_inverse (h : ContDiff ℝ 1 F)
    (hd : ∀ z, ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ F z) :
    IsLocalHomeomorph F := by
  intro z
  obtain ⟨L,hL⟩ := hd z
  have hl := h.hasStrictFDerivAt (x:=z) one_ne_zero
  rw [← hL] at hl
  exact ⟨hl.toOpenPartialHomeomorph F,hl.mem_toOpenPartialHomeomorph_source,rfl⟩

theorem smooth_principal (hk : k < 1) (hm : ContDiff ℝ 1 μ) (hc : HasCompactSupport μ)
    (hb : ∀ z, ‖μ z‖ ≤ (k:ℝ)) :
    ∃ (H : ℂ ≃ₜ ℂ) (g : ℂ → ℂ), ContDiff ℝ 1 H ∧ Continuous g ∧
      Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0) ∧
      ∀ z, fderiv ℝ H z = wirtingerPartsCLM (Complex.exp (g z)) (μ z * Complex.exp (g z)) := by
  obtain ⟨g,u,v,hg,ht,hw,he⟩ := solve_log hk hm hc hb
  have h := logarithmic_form hm hc hg ht hw he
  let a := Complex.exp ∘ g
  let b := μ * a
  let F : ℂ → ℂ := id + cauchyTransform b
  have ha : Continuous a := Complex.continuous_exp.comp hg
  have hcb : Continuous b := hm.continuous.mul ha
  have hsb : HasCompactSupport b := hc.mul_right
  have htb := hsb.tendsto_cauchyTransform_cobounded (hcb.integrable_of_hasCompactSupport hsb)
  have hT : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) := by
    simpa only [F,Pi.add_apply,id_eq,add_sub_cancel_left] using htb
  obtain ⟨R,hr⟩ := hsb.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hcb.norm.continuousOn
  have hcb' := continuous_cauchyTransform_of_norm_le hcb.aestronglyMeasurable
    ((subset_tsupport b).trans hr) (M:=max M 0) (by
      refine .of_forall fun z => ?_
      by_cases hz : b z = 0
      · simp [hz]
      · exact le_max_of_le_left (hM (mem_image_of_mem _ (hr (subset_tsupport b hz)))) )
  have hid : HasWeakFDerivOn volume ⊤ (id : ℂ → ℂ) (fderiv ℝ id) :=
    hasWeakFDerivOn_of_differentiableOn (by
      rw [show fderiv ℝ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℝ ℂ from funext fun _ => fderiv_id]
      exact continuousOn_const.locallyIntegrableOn (⊤ : Opens ℂ).isOpen.measurableSet) (fun _ _ => differentiableAt_id)
  have hF : HasWeakFDerivOn volume ⊤ F (fun z => wirtingerPartsCLM (a z) (b z)) := by
    apply (hid.add h).congr_ae_deriv
    refine .of_forall fun z => ?_
    ext w
    simp only [Pi.add_apply,add_apply,fderiv_id,ContinuousLinearMap.id_apply,
      wirtingerPartsCLM_apply,smul_eq_mul,a,b,comp_apply,Pi.mul_apply]
    ring
  have hf (z : ℂ) := hF.hasFDerivAt_of_continuousOn (continuous_id.add hcb').continuousOn
    (ha.wirtingerPartsCLM hcb).continuousOn (show z ∈ (⊤ : Opens ℂ) from mem_univ _)
  have he' : fderiv ℝ F = fun z => wirtingerPartsCLM (a z) (b z) := funext fun z => (hf z).fderiv
  have hd : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨fun z => (hf z).differentiableAt,
    he'.symm ▸ ha.wirtingerPartsCLM hcb⟩
  have hl : IsLocalHomeomorph F := by
    apply local_inverse hd
    intro z
    rw [he']
    apply parts_invertible
    rw [show b z = μ z * a z from rfl,norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (Complex.exp_ne_zero _))
      ((hb z).trans_lt (by exact_mod_cast hk))
  obtain ⟨H,hH⟩ := global_inverse hl hT
  exact ⟨H,g,by rwa [hH],hg,by rwa [hH],by rw [hH,he']; exact fun _ => rfl⟩

end LeanLibrary.Beltrami
