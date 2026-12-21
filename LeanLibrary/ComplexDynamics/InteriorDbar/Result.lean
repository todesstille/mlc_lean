module

public import LeanLibrary.ComplexDynamics.InteriorDbar.Approximation
public import TauCeti.Analysis.Complex.Wirtinger.Mollification
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! InteriorDbar — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InteriorDbar

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open scoped Convolution ComplexConjugate
variable {U W Ω : Opens ℂ} {F G : ℂ → ℂ}

theorem limits (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (hf : ContinuousOn F Ω) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ 1 (u n)) ∧ TendstoUniformlyOn u F atTop K ∧
      ∀ S ⊆ K, Tendsto (fun n => ∫ z in S, conjWirtingerDeriv (u n) z 1)
        atTop (𝓝 (∫ z in S, G z)) := by
  obtain ⟨u,hu,ht,hl⟩ := approximate h hf hk hs
  have hc : ∀ n, ContDiff ℝ 1 (u n) := fun n => (hu n).of_le (by simp)
  refine ⟨u,hc,ht,?_⟩
  intro S hS
  have hi := h.locallyIntegrableOn_deriv.integrableOn_compact_subset hs hk
  refine tendsto_integral_of_L1 (F := fun n z => conjWirtingerDeriv (u n) z 1)
    G (hi.mono_set hS).aestronglyMeasurable (Eventually.of_forall fun n =>
      (((hc n).continuous_conjWirtingerDeriv_apply 1).continuousOn.integrableOn_compact hk
        ).mono_set hS) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
    (fun _ => lintegral_mono_set hS)

theorem boundary_limit {K : Set ℂ} (hk : IsCompact K)
    {u : ℕ → ℂ → ℂ} (hu : ∀ n, Continuous (u n))
    (hf : ContinuousOn F K) (ht : TendstoUniformlyOn u F atTop K)
    {a b : ℝ} {γ w : ℝ → ℂ} (hc : ContinuousOn γ (uIcc a b))
    (hs : MapsTo γ (uIcc a b) K) (hw : IntervalIntegrable w volume a b) :
    Tendsto (fun n => ∫ t in a..b, u n (γ t) * w t)
      atTop (𝓝 (∫ t in a..b, F (γ t) * w t)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => (1+C) * ‖w t‖)
  · filter_upwards with n
    exact (intervalIntegrable_iff.mp
      (hw.continuousOn_mul ((hu n).comp_continuousOn hc))).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with n hn
    filter_upwards with t ht'
    have hz := hs (uIoc_subset_uIcc ht')
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hd := hn _ hz
    rw [dist_comm,dist_eq_norm] at hd
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd.le (hC _ hz))
  · exact hw.norm.const_mul _
  filter_upwards with t ht'
  exact (ht.tendsto_at (hs (uIoc_subset_uIcc ht'))).mul tendsto_const_nhds

end LeanLibrary.InteriorDbar
