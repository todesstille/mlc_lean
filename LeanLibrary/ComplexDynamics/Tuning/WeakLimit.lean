module

public import LeanLibrary.ComplexDynamics.Tuning.Obstruction
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-! Limits of weak conjugate Wirtinger derivatives with local L² bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

variable {Ω : Opens ℂ} {M : ℕ → ℂ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}
  {W : ℕ → PlaneLp 2} {w₀ : PlaneLp 2} {B : ℝ} {a₀ : ℕ → ℝ}

theorem compact_test_tendsto (hM : ∀ i, Continuous (M i)) (hf : Continuous f)
    (ht : TendstoLocallyUniformly M f atTop) {ψ : ℂ → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ z, ψ z • M i z) atTop (𝓝 (∫ z, ψ z • f z)) := by
  let b := fun z => ‖ψ z‖ * (‖f z‖ + 1)
  have hb : Integrable b := by
    refine (show Continuous b by unfold b; fun_prop).integrable_of_hasCompactSupport
      (hs.mono ?_)
    exact fun z hz hn => hz (by simp [b,hn])
  refine tendsto_integral_filter_of_dominated_convergence b
    (.of_forall fun i => (hc.smul (hM i)).aestronglyMeasurable) ?_ hb ?_
  · have hh := tendstoLocallyUniformly_iff_forall_isCompact.mp ht (tsupport ψ) hs
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh 1 one_pos] with i hi
    refine .of_forall fun z => ?_
    by_cases hz : ψ z = 0
    · simp [hz,b]
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := hi z (subset_tsupport _ hz)
    have h' := norm_sub_norm_le (M i z) (f z)
    rw [dist_comm,dist_eq_norm] at h
    linarith
  · exact .of_forall fun z => (ht.tendsto_comp hf.continuousAt
      (tendsto_const_nhds (x:=z))).const_smul (ψ z)

theorem line_test_tendsto (hM : ∀ i, Continuous (M i)) (hf : Continuous f)
    (ht : TendstoLocallyUniformly M f atTop)
    (φ : TestFunction Ω ℝ ⊤) (y : ℂ) :
    Tendsto (fun i => ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z y • M i z) atTop
      (𝓝 (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z y • f z)) := by
  have he (z) : lineDeriv ℝ (φ : ℂ → ℝ) z y = fderiv ℝ (φ : ℂ → ℝ) z y :=
    (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
  simp only [he]
  refine compact_test_tendsto hM hf ht
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const) ?_
  exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g:=fun D : ℂ →L[ℝ] ℝ => D y) rfl

theorem test_functional (φ : TestFunction Ω ℝ ⊤) :
    ∃ T : PlaneLp 2 →L[ℂ] ℂ, ∀ h : PlaneLp 2, T h = ∫ z, φ z • h z := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let ψ := fun z => (φ z : ℂ)
  have hm : MemLp ψ 2 volume := (continuous_ofReal.comp φ.continuous).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp))
  refine ⟨B.lpPairing volume 2 2 (hm.toLp ψ),fun h => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [hz,real_smul]
  rfl

/-- The weak L² limit is identified by the distributional equation even
when the maps themselves only converge locally uniformly. -/
theorem weak_bar_limit (hM : ∀ i, Continuous (M i)) (hf : Continuous f)
    (ht : TendstoLocallyUniformly M f atTop)
    (hW : ∀ᶠ i in atTop, HasWeakConjWirtingerDerivOn volume Ω (M i) (W i))
    (hw : ∀ T : PlaneLp 2 →L[ℂ] ℂ, Tendsto (fun i => T (W i)) atTop (𝓝 (T w₀))) :
    HasWeakConjWirtingerDerivOn volume Ω f w₀ := by
  refine hasWeakConjWirtingerDerivOn_iff.mpr ⟨inferInstance,
    hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    ((Lp.memLp w₀).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun φ => ?_⟩
  obtain ⟨T,hT⟩ := test_functional φ
  have hh := (hw T).const_smul (-(2:ℂ))
  rw [hT w₀] at hh
  refine tendsto_nhds_unique ((line_test_tendsto hM hf ht φ 1).add
    ((line_test_tendsto hM hf ht φ I).const_smul I)) (hh.congr' ?_)
  filter_upwards [hW] with i hi
  rw [hT]
  exact (hi.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ).symm

theorem weak_extract (hb : ∀ᶠ i in atTop, ‖W i‖ ≤ B) :
    ∃ (s : ℕ → ℕ) (w : PlaneLp 2), StrictMono s ∧
      ∀ T : PlaneLp 2 →L[ℂ] ℂ, Tendsto (fun i => T (W (s i))) atTop (𝓝 (T w)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let t (i : ℕ) := N+i
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_left h N
  have hu : IsBounded (range (W ∘ t)) :=
    isBounded_iff_forall_norm_le.mpr ⟨B,forall_mem_range.mpr fun i => hN (t i) (Nat.le_add_right _ _)⟩
  obtain ⟨w,s,hm,hw⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure
    (isCompact_closure_toWeakSpace_of_isBounded
      (Lp.surjective_inclusionInDoubleDual (𝕜:=ℂ) (by norm_num) (by norm_num)) hu)
    (u:=W ∘ t) (fun i => mem_range_self i)
  exact ⟨t ∘ s,w,ht.comp hm,tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw⟩

theorem weak_vanish (hk : IsCompact K)
    (hw : ∀ T : PlaneLp 2 →L[ℂ] ℂ, Tendsto (fun i => T (W i)) atTop (𝓝 (T w₀)))
    (hz : Tendsto (fun i => (eLpNorm (W i : ℂ → ℂ) 2 (volume.restrict K)).toReal)
      atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict K, w₀ z = 0 := by
  let η := K.indicator (fun _ => (1:ℂ))
  obtain ⟨R,hr⟩ := hk.isBounded.subset_closedBall 0
  have hd : Data η 1 R := by
    refine ⟨(measurable_const.indicator hk.measurableSet).aestronglyMeasurable,
      .of_forall fun z => ?_,.of_forall fun z hn => indicator_of_notMem (mt (@hr z) hn) _⟩
    by_cases h : z ∈ K <;> simp [η,h]
  obtain ⟨P,_,hp⟩ := multiplier_operator hd (ContinuousLinearMap.id ℂ (PlaneLp 2))
  have he (v : PlaneLp 2) : (P v : ℂ → ℂ) =ᵐ[volume] K.indicator (v : ℂ → ℂ) := by
    filter_upwards [hp v] with z h
    by_cases hm : z ∈ K <;> simp [h,η,hm]
  have ht : Tendsto (fun i => P (W i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hz.congr' (.of_forall fun i => ?_)
    change _ = ‖P (W i)‖
    rw [Lp.norm_def,eLpNorm_congr_ae (he _),eLpNorm_indicator_eq_eLpNorm_restrict
      hk.measurableSet.nullMeasurableSet]
  have hh : P w₀ = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R:=ℂ)
    intro T
    have hu := (T.continuous.tendsto 0).comp ht
    rw [map_zero] at hu
    exact tendsto_nhds_unique (hw (T.comp P)) hu
  have hv := he w₀
  rw [hh] at hv
  filter_upwards [ae_restrict_of_ae (hv.symm.trans (Lp.coeFn_zero ℂ 2 volume)),ae_restrict_mem hk.measurableSet]
    with z he hz
  rw [indicator_of_mem hz] at he
  exact he

end LeanLibrary.Tuning
