module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Smoothing
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! Weak chain rule for a continuous W¹² outer map and an inner map of bounded distortion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

variable {k : ℝ}

theorem pull_limit (hk : 0 ≤ k) (hd : DistortionOn f D V k) (hi : InjOn f V)
    (hc : ContinuousOn f V) (hm : MapsTo f V W) (hv : Bornology.IsBounded (V : Set ℂ))
    (hme : AEStronglyMeasurable D (volume.restrict V)) (ha : Measurable A)
    {B : ℕ → ℂ → ℂ →L[ℝ] ℂ} (hB : ∀ n, Continuous (B n))
    (ht : Tendsto (fun n => eLpNorm (B n - A) 2 (volume.restrict W)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in V, ‖pull f D (B n) z - pull f D A z‖ₑ) atTop (𝓝 0) := by
  let μ := volume.restrict (V : Set ℂ)
  have he : μ univ ≠ ∞ := by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hv.measure_lt_top.ne
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k ^ (1 / 2 : ℝ)) ht
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  have hl := ENNReal.Tendsto.mul_const
    (b := μ univ ^ (1/(1 : ℝ≥0∞).toReal - 1/(2 : ℝ≥0∞).toReal)) ht'
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) he))
  rw [mul_zero,zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) fun n => ?_
  have h := (hB n).measurable.sub ha
  have hu := pull_measurable hc hme h
  have hu' := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hu
  rw [eLpNorm_one_eq_lintegral_eNorm hu] at hu'
  simpa only [pull,Pi.sub_apply,ContinuousLinearMap.sub_comp] using
    hu'.trans (mul_le_mul_left (pull_L2_bound hk hd hi hc hm hme h) _)

theorem weak_chain (hk : 0 ≤ k) (hd : DistortionOn f D V k) (hi : InjOn f V)
    (hc : ContinuousOn f V) (hm : MapsTo f V W) (hv : Bornology.IsBounded (V : Set ℂ))
    (hf : HasWeakFDerivOn volume V f D) (he : MemLp D 2 (volume.restrict V))
    (hg : ContinuousOn g (closure (U : Set ℂ))) (hw : HasWeakFDerivOn volume U g A)
    (ha : MemLp A 2 (volume.restrict U)) (ha' : Measurable A)
    (hb : Bornology.IsBounded (U : Set ℂ)) (hs : closure (W : Set ℂ) ⊆ U) :
    HasWeakFDerivOn volume V (g ∘ f) (pull f D A) ∧ MemLp (pull f D A) 2 (volume.restrict V) := by
  have hm' := hm.mono_right (subset_closure.trans hs)
  have hp : MemLp (pull f D A) 2 (volume.restrict V) :=
    lt_of_le_of_lt (pull_L2_bound hk hd hi hc hm' he.aestronglyMeasurable ha')
      (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).lt_top ha.eLpNorm_lt_top)
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr hv.measure_lt_top.ne
  obtain ⟨u,B,hB,hu,ht,ht'⟩ := smooth_approx hg hw ha hb hs
  refine ⟨hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((hg.comp hc (hm'.mono_right subset_closure)).locallyIntegrableOn V.isOpen.measurableSet)
    (fun v => IntegrableOn.locallyIntegrableOn
      ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hp.integrable (by norm_num))))
    ?_ (TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub ((ht.comp f).mono hm) hv.measure_lt_top.ne)
    (pull_limit hk hd hi hc hm hv he.aestronglyMeasurable ha' hB ht'),hp⟩
  intro n
  have hs' : ContDiffOn ℝ 1 (u n) W := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) W.isOpen).mpr
      ⟨fun z hz => (hu n z hz).differentiableAt.differentiableWithinAt,by simp,
        contDiffOn_zero.mpr ?_⟩
    exact (hB n).continuousOn.congr fun z hz => (hu n z hz).fderiv
  apply (hf.contDiffOn_comp hc W.isOpen hs' hm).congr_ae_deriv
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
  simp only [pull,(hu n _ (hm hz)).fderiv]

end LeanLibrary.HybridRigidity
