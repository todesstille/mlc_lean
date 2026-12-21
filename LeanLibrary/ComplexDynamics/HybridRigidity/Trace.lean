module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Chain

/-! Cauchy–Riemann traces and changes of coordinates on compact sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

variable {K L : Set ℂ}

/-- The Cauchy–Riemann condition is imposed only almost everywhere on K. -/
def TraceOn (K : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ (U : Opens ℂ) (A : ℂ → ℂ →L[ℝ] ℂ), K ⊆ U ∧ ContinuousOn g U ∧
    HasWeakFDerivOn volume U g A ∧ MemLp A 2 (volume.restrict U) ∧
    ∀ᵐ z ∂volume.restrict K, A z 1 + I * A z I = 0

/-- Only one of the two inverse charts needs a distortion bound. -/
def QCOn (L : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (V : Opens ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (k : ℝ), L ⊆ V ∧ ContinuousOn f V ∧
    InjOn f V ∧ HasWeakFDerivOn volume V f D ∧ MemLp D 2 (volume.restrict V) ∧
    0 ≤ k ∧ DistortionOn f D V k

theorem scalar_differential {B : ℂ →L[ℝ] ℂ} (h : B 1 + I * B I = 0) (z : ℂ) :
    B z = z * B 1 := by
  have he : B I = I * B 1 := by
    have hh := congrArg (fun w => I*w) h
    simp only [mul_add,← mul_assoc,I_mul_I,neg_one_mul,mul_zero] at hh
    exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hh : I * B 1 - B I = 0)).symm
  have hz : z.re • (1:ℂ) + z.im • I = z := by simp [real_smul]
  calc
    B z = B (z.re • (1:ℂ) + z.im • I) := congrArg B hz.symm
    _ = (z.re • (1:ℂ) + z.im • I) * B 1 := by
      rw [map_add,map_smul,map_smul,he,real_smul,real_smul,real_smul,real_smul]; ring
    _ = _ := by rw [hz]

/-- Choose a Borel representative. Resetting the exceptional values on K
avoids any presupposed null-set theorem for the inverse map. -/
theorem trace_rep (hm : MeasurableSet K) (ha : MemLp A 2 (volume.restrict U))
    (h : ∀ᵐ z ∂volume.restrict K, A z 1 + I * A z I = 0) :
    ∃ B, Measurable B ∧ A =ᵐ[volume.restrict (U : Set ℂ)] B ∧
      ∀ z ∈ K, ∀ w : ℂ, B z w = w * B z 1 := by
  classical
  let C := ha.aestronglyMeasurable.mk A
  have he : A =ᵐ[volume.restrict (U : Set ℂ)] C := ha.aestronglyMeasurable.ae_eq_mk
  have hc : Measurable C := ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let S := K ∩ {z | C z 1 + I * C z I = 0}ᶜ
  have hs : MeasurableSet S := by
    have hm' : Continuous (fun B : ℂ →L[ℝ] ℂ => B 1 + I * B I) := by fun_prop
    exact hm.inter (measurableSet_eq_fun (hm'.measurable.comp hc) measurable_const).compl
  refine ⟨Sᶜ.indicator C,hc.indicator hs.compl,?_,?_⟩
  · have hh := (ae_restrict_iff' hm).mp h
    filter_upwards [he,ae_restrict_of_ae hh] with z hz hz'
    have hz'' : z ∉ S := fun hs' => hs'.2 (by rw [mem_ofPred_eq,← hz]; exact hz' hs'.1)
    exact hz.trans (indicator_of_mem (mem_compl hz'') C).symm
  · intro z hz
    apply scalar_differential
    by_cases hz' : z ∈ S
    · simp [indicator_of_notMem (notMem_compl_iff.mpr hz')]
    · rw [indicator_of_mem (mem_compl hz')]
      exact by_contra fun h' => hz' ⟨hz,h'⟩

theorem TraceOn.chain (hg : TraceOn K g) (hk : IsCompact K)
    (hi : L ⊆ V) (hc : ContinuousOn f V) (hj : InjOn f V) (hm : MapsTo f L K)
    (hf : HasWeakFDerivOn volume V f D) (he : MemLp D 2 (volume.restrict V))
    {k : ℝ} (hn : 0 ≤ k) (hd : DistortionOn f D V k) (hl : IsCompact L) :
    ∃ (T : Opens ℂ) (B : ℂ → ℂ →L[ℝ] ℂ), L ⊆ T ∧ ContinuousOn (g ∘ f) T ∧
      HasWeakFDerivOn volume T (g ∘ f) (pull f D B) ∧ MemLp (pull f D B) 2 (volume.restrict T) ∧
      ∀ z ∈ K, ∀ w : ℂ, B z w = w * B z 1 := by
  obtain ⟨O,A,hO,hg',hw,ha,hr⟩ := hg
  obtain ⟨B,hB,heq,hcr⟩ := trace_rep hk.isClosed.measurableSet ha hr
  have ha' : MemLp B 2 (volume.restrict O) := by
    rw [memLp_iff,← eLpNorm_congr_ae heq]
    exact ha
  obtain ⟨u,hu,hu',huo,hbu⟩ := exists_open_between_and_isCompact_closure hk O.isOpen hO
  obtain ⟨w,hw',hwk,hwu,_⟩ := exists_open_between_and_isCompact_closure hk hu hu'
  obtain ⟨t,ht,htl,htv,hbt⟩ := exists_open_between_and_isCompact_closure hl
    (hc.isOpen_inter_preimage V.isOpen hw') (fun z hz => ⟨hi hz,hwk (hm hz)⟩)
  let T : Opens ℂ := ⟨t,ht⟩
  let W : Opens ℂ := ⟨w,hw'⟩
  let U : Opens ℂ := ⟨u,hu⟩
  have htv' : T ≤ V := fun z hz => (htv (subset_closure hz)).1
  have htu : MapsTo f T W := fun z hz => (htv (subset_closure hz)).2
  have huo' : U ≤ O := subset_closure.trans huo
  have hchain := weak_chain hn (ae_restrict_of_ae_restrict_of_subset htv' hd) (hj.mono htv')
    (hc.mono htv') htu (hbt.isBounded.subset subset_closure) (hf.mono htv')
    (he.mono_measure (Measure.restrict_mono htv' le_rfl)) (hg'.mono huo)
    ((hw.congr_ae_deriv heq).mono huo') (ha'.mono_measure (Measure.restrict_mono huo' le_rfl)) hB
    (hbu.isBounded.subset subset_closure) hwu
  exact ⟨T,B,htl,hg'.comp (hc.mono htv')
    (htu.mono_right (subset_closure.trans (hwu.trans huo'))),hchain.1,hchain.2,hcr⟩

/-- Compute the differential of the transition. Applying the same chain
rule to the identity first proves conformality of the inverse on L. -/
theorem transition_trace {h : ℂ → ℂ} (hh : TraceOn K h) (hg : TraceOn K g)
    (hq : QCOn L f) (hk : IsCompact K) (hl : IsCompact L) (hm : MapsTo f L K)
    {S : Set ℂ} (ho : IsOpen S) (hi : L ⊆ S) (he : LeftInvOn h f S) :
    TraceOn L (g ∘ f) := by
  obtain ⟨O,D,k,hi',hc,hj,hf,ha,hn,hd⟩ := hq
  obtain ⟨V,A,hv,_,hw,_,hA⟩ := hh.chain hk hi' hc hj hm hf ha hn hd hl
  obtain ⟨T,B,ht,htc,htw,htb,hB⟩ := hg.chain hk hi' hc hj hm hf ha hn hd hl
  let W : Opens ℂ := ⟨(V : Set ℂ) ∩ S,V.isOpen.inter ho⟩
  have hw' : HasWeakFDerivOn volume W id (pull f D A) := by
    refine (hw.mono (show W ≤ V from inter_subset_left)).congr_ae ?_
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    exact he hz.2
  have hid := hw'.ae_eq_fderiv (by
    rw [show fderiv ℝ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℝ ℂ from funext fun _ => fderiv_id]
    exact continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet) (fun _ _ => differentiableAt_id)
  refine ⟨T,pull f D B,ht,htc,htw,htb,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show L ⊆ W from subset_inter hv hi) hid,ae_restrict_mem hl.isClosed.measurableSet] with z hz hz'
  rw [fderiv_id] at hz
  have he' (w : ℂ) : D z w * A (f z) 1 = w := by
    rw [← hA _ (hm hz') (D z w)]
    exact DFunLike.congr_fun hz w
  have ha' : A (f z) 1 ≠ 0 := by
    intro h
    simpa [h] using he' 1
  have he'' : D z I = I * D z 1 := by
    apply mul_right_cancel₀ ha'
    rw [he',mul_assoc,he',mul_one]
  change B (f z) (D z 1) + I * B (f z) (D z I) = 0
  rw [hB _ (hm hz') (D z 1),hB _ (hm hz') (D z I),he'',← mul_assoc I,← mul_assoc I,
    I_mul_I,neg_one_mul,neg_mul,add_neg_cancel]

end LeanLibrary.HybridRigidity
