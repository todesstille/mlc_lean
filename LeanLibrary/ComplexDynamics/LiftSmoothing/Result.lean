module

public import LeanLibrary.ComplexDynamics.LiftSmoothing.Density

/-! LiftSmoothing — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSmoothing







open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Convolution ComplexConjugate
open LeanLibrary.InteriorDbar LeanLibrary.PeriodTiles LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect
variable {K : Set ℂ} {F : ℂ → ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

theorem line_norm_cont (hf : ContDiff ℝ 1 F) (v : ℂ) :
    Continuous (fun z => ‖fderiv ℝ F z v‖) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm

theorem cost_cont (hf : ContDiff ℝ 1 F) : Continuous (density (fderiv ℝ F)) :=
  (line_norm_cont hf 1).add (line_norm_cont hf I)

theorem line_cost (h : HasWeakFDerivOn volume ⊤ F E) (hf : Continuous F)
    (hk : IsCompact K) (φ : ℕ → ContDiffBump (0:ℂ)) (ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (hd : ∀ n, ContDiff ℝ 1 (smooth (φ n) F)) (v : ℂ) :
    Tendsto (fun n => ∫ z in K, ‖fderiv ℝ (smooth (φ n) F) z v‖)
      atTop (𝓝 (∫ z in K, ‖E z v‖)) := by
  refine tendsto_integral_of_L1 (F:=fun n z => ‖fderiv ℝ (smooth (φ n) F) z v‖) _
    ((direction_local h v).integrableOn_isCompact hk).norm.aestronglyMeasurable
    (Eventually.of_forall fun n => (line_norm_cont (hd n) v).continuousOn.integrableOn_compact hk) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_setLIntegral_enorm_normed_convolution_sub ht (direction_local h v) hk)
    (fun _ => zero_le) (fun n => lintegral_mono fun z => ?_)
  rw [smooth_line h hf _ (hd n),eNorm_le_iff_norm_le]
  rw [Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

/-- Smooth maps need not be injective. The limiting field will be a
homeomorphism when the estimate is applied to the lifted hybrid. -/
theorem approximate (h : HasWeakFDerivOn volume ⊤ F E) (hf : Continuous F) (hk : IsCompact K) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ 1 (u n)) ∧ TendstoUniformlyOn u F atTop K ∧
      Tendsto (fun n => ∫ z in K, density (fderiv ℝ (u n)) z)
        atTop (𝓝 (∫ z in K, density E z)) := by
  let φ : ℕ → ContDiffBump (0:ℂ) := ContDiffBump.shrinking one_pos
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hd (n) : ContDiff ℝ 1 (smooth (φ n) F) :=
    ((φ n).hasCompactSupport_normed.contDiff_convolution_left _ (show ContDiff ℝ (↑(⊤ : ℕ∞)) ((φ n).normed volume) from (φ n).contDiff_normed)
      (hf.locallyIntegrable (μ:=volume))).of_le (by simp)
  have hc : UniformContinuousOn F (thickening 1 K) :=
    (hk.cthickening.uniformContinuousOn_of_continuous hf.continuousOn).mono
      (thickening_subset_cthickening _ _)
  refine ⟨fun n => smooth (φ n) F,hd,
    ContDiffBump.tendstoUniformlyOn_normed_convolution ht one_pos hc hf.aestronglyMeasurable,?_⟩
  have h₁ := line_cost h hf hk φ ht hd 1
  have h₂ := line_cost h hf hk φ ht hd I
  unfold density
  rw [integral_add ((direction_local h 1).integrableOn_isCompact hk).norm
    ((direction_local h I).integrableOn_isCompact hk).norm]
  exact (h₁.add h₂).congr (fun n =>
    (integral_add ((line_norm_cont (hd n) 1).continuousOn.integrableOn_compact hk)
      ((line_norm_cont (hd n) I).continuousOn.integrableOn_compact hk)).symm)

end LeanLibrary.LiftSmoothing
