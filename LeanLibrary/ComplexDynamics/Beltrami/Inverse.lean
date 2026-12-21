module

public import LeanLibrary.ComplexDynamics.Beltrami.Global
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! Inverse coefficients and a two-sided estimate for smooth plane maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
variable {H : ℂ ≃ₜ ℂ}

/-- Smooth in both variables is unnecessary. A nondegenerate continuous
differential is sufficient to control the coefficient of the inverse. -/
structure Regular (μ : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) : Prop where
  continuous : Continuous μ
  infinity : Tendsto (fun z => H z - z) (cobounded ℂ) (𝓝 0)
  derivative : ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧
    ∀ z, HasFDerivAt H (wirtingerPartsCLM (a z) (μ z * a z)) z

theorem regular_exists (hk : k < 1) (hm : ContDiff ℝ 1 μ) (hc : HasCompactSupport μ)
    (hb : ∀ z, ‖μ z‖ ≤ (k:ℝ)) : ∃ H, Regular μ H := by
  obtain ⟨H,g,hH,hg,ht,he⟩ := smooth_principal hk hm hc hb
  refine ⟨H,hm.continuous,ht,Complex.exp ∘ g,Complex.continuous_exp.comp hg,
    fun z => Complex.exp_ne_zero _,fun z => ?_⟩
  exact he z ▸ (hH.differentiable one_ne_zero z).hasFDerivAt

theorem inverse_at {z : ℂ} {a m : ℂ} (ha : a ≠ 0) (hm : ‖m‖ < 1)
    (h : HasFDerivAt H (wirtingerPartsCLM a (m*a)) (H.symm z)) :
    HasFDerivAt H.symm (wirtingerPartsCLM (a*(1-m*conj m))⁻¹
      ((-m*a/conj a)*(a*(1-m*conj m))⁻¹)) z := by
  obtain ⟨L,hL⟩ := parts_invertible (show ‖m*a‖ < ‖a‖ by
    rw [norm_mul]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr ha) hm)
  rw [← hL] at h
  have hh := HasFDerivAt.of_local_left_inverse H.symm.continuous.continuousAt h
    (.of_forall H.apply_symm_apply)
  have hc : conj a ≠ 0 := by simpa using ha
  have hn : 1 - m * conj m ≠ 0 := sub_ne_zero.mpr fun h' => by
    have hu := congrArg norm h'
    rw [norm_one,norm_mul,Complex.norm_conj] at hu
    exact ((mul_le_of_le_one_left (norm_nonneg m) hm.le).trans_lt hm).ne hu.symm
  convert hh using 1
  ext w
  obtain ⟨v,rfl⟩ := L.surjective w
  rw [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply]
  change wirtingerPartsCLM _ _ ((L : ℂ →L[ℝ] ℂ) v) = v
  rw [hL]
  simp only [wirtingerPartsCLM_apply,smul_eq_mul,map_add,map_mul,starRingEnd_self_apply]
  field_simp
  ring

theorem Regular.inverse (h : Regular μ H) (hb : ∀ z, ‖μ z‖ < 1) :
    ∃ ν : ℂ → ℂ, Regular ν H.symm ∧ ∀ z, ‖ν z‖ = ‖μ (H.symm z)‖ := by
  obtain ⟨a,ha,hn,hd⟩ := h.derivative
  let m := μ ∘ H.symm
  let b := a ∘ H.symm
  have hc : Continuous m := h.continuous.comp H.symm.continuous
  have hc' : Continuous b := ha.comp H.symm.continuous
  have hne (z) : b z ≠ 0 := hn _
  have hn' (z) : conj (b z) ≠ 0 := by simpa using hne z
  have hm (z) : 1 - m z * conj (m z) ≠ 0 := sub_ne_zero.mpr fun he => by
    have ht := congrArg norm he
    rw [norm_one,norm_mul,Complex.norm_conj] at ht
    have hl : ‖m z‖ < 1 := hb _
    exact ((mul_le_of_le_one_left (norm_nonneg _) hl.le).trans_lt hl).ne ht.symm
  refine ⟨fun z => -m z * b z / conj (b z),⟨?_,?_,fun z => (b z*(1-m z*conj (m z)))⁻¹,
    ?_,fun z => inv_ne_zero (mul_ne_zero (hne z) (hm z)),
    fun z => inverse_at (hne z) (hb _) (hd _)⟩,fun z => ?_⟩
  · exact (hc.neg.mul hc').div hc'.star hn'
  · have ht := h.infinity
    rw [cobounded_eq_cocompact] at ht ⊢
    simpa [comp_def] using (ht.comp
      (isProperMap_iff_tendsto_cocompact.mp H.symm.isProperMap).2).neg
  · exact (hc'.mul (continuous_const.sub (hc.mul hc.star))).inv₀ (fun z => mul_ne_zero (hne z) (hm z))
  · rw [norm_div,norm_mul,norm_neg,Complex.norm_conj,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hne z))]
    rfl

theorem Regular.solution (h : Regular μ H) (d : Data μ k R) :
    ∃ u v, Solution μ 2 H u v := by
  obtain ⟨a,ha,_,hd⟩ := h.derivative
  let v := μ * a
  let u := fun z => a z - 1
  have he : ∀ᵐ z ∂volume, v z = μ z * (1 + u z) := .of_forall fun z => by
    simp [v,u]
  have ho : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0 := by
    filter_upwards [d.outside] with z hz using fun h' => by simp [v,hz h']
  have hv : MemLp v 2 volume := by
    apply MemLp.ae_eq (cutoff_ae ho)
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    have hc : Continuous v := h.continuous.mul ha
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hc.norm.continuousOn
    apply MemLp.of_bound hc.aestronglyMeasurable.restrict M
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz using hM (mem_image_of_mem _ hz)
  have hw (V : Opens ℂ) : HasWeakFDerivOn volume V H
      (fun z => wirtingerPartsCLM (1 + u z) (v z)) := by
    have hh : fderiv ℝ H = fun z => wirtingerPartsCLM (a z) (v z) := funext fun _ => (hd _).fderiv
    have hc : Continuous (fderiv ℝ H) := hh.symm ▸ ha.wirtingerPartsCLM (h.continuous.mul ha)
    have h' := hasWeakFDerivOn_of_differentiableOn (μ:=volume) (Ω:=V)
      (hc.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)
      (fun z _ => (hd z).differentiableAt)
    simpa only [hh,u,add_sub_cancel] using h'
  have hu := (reconstruct H.continuous h.infinity (hw ⊤) hv ho).2
  exact ⟨u,v,H.continuous,h.infinity,(Lp.memLp _).ae_eq hu.symm,hv,hw,he⟩

end LeanLibrary.Beltrami
