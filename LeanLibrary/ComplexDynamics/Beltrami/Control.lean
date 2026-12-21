module

public import LeanLibrary.ComplexDynamics.Beltrami.Stability

/-! Uniform control of normalized charts and their inverses. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem solution_control_exponents (hk : k < 1) (R : ℝ) :
    ∃ (p q : ℝ≥0∞) (B : ℝ), 2 < p ∧ p ≠ ∞ ∧ q < 2 ∧ p.HolderConjugate q ∧
      ∀ {μ H r u v}, Data μ k R → 2 ≤ r → Solution μ r H u v → Controlled p R B H := by
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hs⟩ := principal_exists hk
  let b := (closedBall (0:ℂ) R).indicator (fun _ => (k:ℝ))
  have hm : MemLp b p volume := memLp_indicator_const p measurableSet_closedBall.nullMeasurableSet
    _ (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨p,q,(eLpNorm b p volume).toReal / (1 - ↑(k*C)),hp,ht,hq,hc,?_⟩
  intro μ H r a b' d hr hg
  obtain ⟨F,u,v,hf,hv,_,_⟩ := hs d
  have hh : (H : ℂ → ℂ) = F := (solution_unique hk d hr hp.le hg hf).1
  have he := cutoff_ae (hf.decay_source d)
  have he' := hf.second.ae_eq he.symm
  refine ⟨_,he',support_indicator_subset,?_,?_⟩
  · rw [eLpNorm_congr_ae he]
    apply hv.trans
    refine div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hm.eLpNorm_lt_top.ne (eLpNorm_mono_ae d.measurable ?_))
      (sub_nonneg.mpr (by exact_mod_cast hn.le : ((k*C:ℝ≥0):ℝ) ≤ 1))
    filter_upwards [d.bound,d.outside] with z h1 h2
    by_cases hz : z ∈ closedBall (0:ℂ) R
    · simpa [b,hz,Real.norm_eq_abs] using h1
    · simp [b,hz,h2 hz]
  · have hct := continuous_cauchyTransform_of_memLp hq he'
      (show support ((closedBall (0:ℂ) R).indicator v) ⊆ closedBall 0 R from support_indicator_subset)
    rw [hh]
    apply (hf.continuous.ae_eq_iff_eq volume (continuous_id.add hct)).mp
    rw [cauchyTransform_congr_ae he]
    exact (hf.representation hp.le d).1

theorem solution_control (hk : k < 1) (R : ℝ) :
    ∃ (p q : ℝ≥0∞) (B : ℝ), q < 2 ∧ p.HolderConjugate q ∧
      ∀ {μ H r u v}, Data μ k R → 2 ≤ r → Solution μ r H u v → Controlled p R B H := by
  obtain ⟨p,q,B,_,_,hq,hc,hs⟩ := solution_control_exponents hk R
  exact ⟨p,q,B,hq,hc,hs⟩

theorem regular_control (hk : k < 1) (R : ℝ) :
    ∃ (p q : ℝ≥0∞) (B : ℝ), q < 2 ∧ p.HolderConjugate q ∧
      ∀ {μ H}, Data μ k R → Regular μ H → Controlled p R B H := by
  obtain ⟨p,q,B,hq,hc,hs⟩ := solution_control hk R
  refine ⟨p,q,B,hq,hc,?_⟩
  intro μ H d h
  obtain ⟨a,b,hg⟩ := h.solution d
  exact hs d le_rfl hg

theorem Regular.inverse_data {H : ℂ ≃ₜ ℂ} {M : ℝ} (h : Regular μ H) (hk : k < 1)
    (hb : ∀ z, ‖μ z‖ ≤ (k:ℝ)) (hs : support μ ⊆ closedBall 0 R)
    (hM : MapsTo H (closedBall 0 R) (closedBall 0 M)) :
    ∃ ν, Data ν k M ∧ Regular ν H.symm := by
  obtain ⟨ν,hν,he⟩ := h.inverse (fun z => (hb z).trans_lt (by exact_mod_cast hk))
  refine ⟨ν,⟨hν.continuous.aestronglyMeasurable,
    .of_forall fun z => (he z).trans_le (hb _), .of_forall fun z hz => ?_⟩,hν⟩
  apply norm_eq_zero.mp
  rw [he]
  have ho : H.symm z ∉ support μ := fun h' => hz (by simpa using hM (hs h'))
  rw [notMem_support.mp ho,norm_zero]

/-- The inverse maps are bounded on each fixed disk and equicontinuous.
This keeps both injectivity and surjectivity in the pointwise limit. -/
theorem homeo_limit {p' q' : ℝ≥0∞} {R' B B' : ℝ}
    (hc : Continuous F) (ht : Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0))
    {f : ℕ → ℂ ≃ₜ ℂ} (hv : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (F z)))
    (hf : ∀ n, Controlled p R B (f n)) (hg : ∀ n, Controlled p' R' B' (f n).symm)
    (hq : q < 2) [p.HolderConjugate q] (hq' : q' < 2) [p'.HolderConjugate q'] :
    ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = F := by
  have hi (x : ℂ) : Tendsto (fun n => (f n).symm (F x)) atTop (𝓝 x) := by
    have hl := controlled_limit (f:=fun n => ⇑(f n).symm) hq' hg (hv x)
    simpa using hl.const_sub x
  have hinj : Injective F := by
    intro x y he
    have hx := hi x
    rw [he] at hx
    exact tendsto_nhds_unique hx (hi y)
  have hsurj : Surjective F := by
    intro y
    obtain ⟨M,hM⟩ := controlled_bound (p:=p') (B:=B') (R:=R') ‖y‖ hq'
    obtain ⟨w,_,s,hs,hw⟩ := (isCompact_closedBall (0:ℂ) M).tendsto_subseq
      (x:=fun n => (f n).symm y) (fun n => hM (hg n) (mem_closedBall_zero_iff.mpr le_rfl))
    have hl := controlled_limit (f:=fun n => ⇑(f (s n))) hq (fun n => hf (s n)) hw
    have hl' : Tendsto (fun n => f (s n) w) atTop (𝓝 y) := by
      simpa [Function.comp_def] using hl.const_sub y
    exact ⟨w,tendsto_nhds_unique ((hv w).comp hs.tendsto_atTop) hl'⟩
  exact ⟨(Equiv.ofBijective F ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed hc
    (proper_normalized hc ht).isClosedMap,rfl⟩

end LeanLibrary.Beltrami
