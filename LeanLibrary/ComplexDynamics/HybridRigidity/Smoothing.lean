module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Distortion
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! Interior approximation with uniform convergence of the values and
strong L² convergence of the gradients. See also Tau Ceti, WeakDeriv.ChainRule (L¹). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open scoped Convolution

theorem smooth_approx (hc : ContinuousOn g (closure (U : Set ℂ)))
    (hw : HasWeakFDerivOn volume U g A) (ha : MemLp A 2 (volume.restrict U))
    (hb : Bornology.IsBounded (U : Set ℂ)) (hi : closure (W : Set ℂ) ⊆ U) :
    ∃ (u : ℕ → ℂ → ℂ) (B : ℕ → ℂ → ℂ →L[ℝ] ℂ), (∀ n, Continuous (B n)) ∧
      (∀ n, ∀ z ∈ W, HasFDerivAt (u n) (B n z) z) ∧ TendstoUniformlyOn u g atTop W ∧
      Tendsto (fun n => eLpNorm (B n - A) 2 (volume.restrict W)) atTop (𝓝 0) := by
  have hk := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  have hk' := hk.of_isClosed_subset isClosed_closure (hi.trans subset_closure)
  obtain ⟨δ,hδ,hi'⟩ := hk'.exists_cthickening_subset_open U.isOpen hi
  let φ : ℕ → ContDiffBump (0:ℂ) := ContDiffBump.shrinking (half_pos hδ)
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
  have hb' (n : ℕ) (z : ℂ) (hz : z ∈ W) : closedBall z (φ n).rOut ⊆ U := by
    have hr : (φ n).rOut < δ := by
      simp only [φ,ContDiffBump.rOut_shrinking]
      exact (div_le_self (half_pos hδ).le (by simp : (1:ℝ) ≤ n+1)).trans_lt (half_lt_self hδ)
    exact fun y hy => hi' (thickening_subset_cthickening δ _
      (mem_thickening_iff.mpr ⟨z,subset_closure hz,(mem_closedBall.mp hy).trans_lt hr⟩))
  let G := (U : Set ℂ).indicator g
  let F := (U : Set ℂ).indicator A
  have hf : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).mpr ha
  have hg : IntegrableOn g U := (hc.integrableOn_compact hk).mono_set subset_closure
  have hG : Integrable G := hg.integrable_indicator U.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (U : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hF : Integrable F := (show IntegrableOn A (U : Set ℂ) volume from ha.integrable (by norm_num)).integrable_indicator U.isOpen.measurableSet
  let B (n : ℕ) := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  refine ⟨fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G,B,
    fun n => (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hF.locallyIntegrable,?_,?_,?_⟩
  · intro n z hz
    simpa only [B,F,G,convolution_flip] using hw.hasFDerivAt_indicator_convolution_normed
      (memLp_one_iff_integrable.mpr hg) ha le_rfl (by norm_num) (φ n) z (hb' n z hz)
  · have hs : thickening δ (closure (W : Set ℂ)) ⊆ U :=
      (thickening_subset_cthickening _ _).trans hi'
    have huc : UniformContinuousOn G (thickening δ (closure (W : Set ℂ))) :=
      ((hk.uniformContinuousOn_of_continuous hc).mono (hs.trans subset_closure)).congr
        (fun z hz => (indicator_of_mem (hs hz) g).symm)
    exact ((ContDiffBump.tendstoUniformlyOn_normed_convolution ht hδ huc
      hG.aestronglyMeasurable).mono subset_closure).congr_right
        (fun z hz => indicator_of_mem (hi (subset_closure hz)) g)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub (by norm_num) ht hf) (fun _ => zero_le) fun n => ?_
    have he : B n - A =ᵐ[volume.restrict (W : Set ℂ)] B n - F := by
      filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
      simp only [Pi.sub_apply,F,indicator_of_mem (hi (subset_closure hz))]
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

end LeanLibrary.HybridRigidity
