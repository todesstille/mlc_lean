module

public import LeanLibrary.ComplexDynamics.Surgery.Existence
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! Conformal changes of coordinates preserve the distortion constant and the hybrid trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

variable {K : Set ℂ} {α β : ℂ} {A : ℂ → ℂ →L[ℝ] ℂ} {U : Opens ℂ}

theorem weak_affine (h : HasWeakFDerivOn volume U g A) (α β : ℂ) :
    HasWeakFDerivOn volume U (fun z => α * g z + β) (α • A) := by
  have hc : HasWeakFDerivOn volume U (fun _ => β) 0 :=
    hasWeakFDerivOn_iff.mpr fun _ => hasWeakLineDerivOn_const β
  have hh := (h.const_smul α).add hc
  rw [add_zero] at hh
  exact hh

theorem affine_trace (h : TraceOn K g) (α β : ℂ) :
    TraceOn K (fun z => α * g z + β) := by
  obtain ⟨U,A,hs,hc,hw,hm,ht⟩ := h
  refine ⟨U,α • A,hs,(continuousOn_const.mul hc).add continuousOn_const,
    weak_affine hw α β,hm.const_smul α,?_⟩
  filter_upwards [ht] with z hz
  change α * A z 1 + I * (α * A z I) = 0
  rw [mul_left_comm I,← mul_add,hz,mul_zero]

theorem det_scale (α : ℂ) (B : ℂ →L[ℝ] ℂ) :
    (α • B).det = ‖α‖^2 * B.det := by
  have he : α • B = (wirtingerPartsCLM α 0).comp B := by
    ext z
    simp [wirtingerPartsCLM_apply,mul_comm]
  rw [he,ContinuousLinearMap.det_comp,wirtinger_det]
  simp

theorem affine_qc {C : ℝ} (h : Controlled C K g) (hα : α ≠ 0) (β : ℂ) :
    Controlled C K (fun z => α * g z + β) := by
  obtain ⟨U,A,hs,hc,hi,hw,hm,hC,hd⟩ := h
  refine ⟨U,α • A,hs,(continuousOn_const.mul hc).add continuousOn_const,
    fun _ hz _ hw he => hi hz hw (mul_left_cancel₀ hα (add_right_cancel he)),
    weak_affine hw α β,hm.const_smul α,hC,?_⟩
  filter_upwards [hd] with z hz
  refine ⟨(hz.1.const_smul α).add_const β,?_⟩
  change ‖α • A z‖^2 ≤ C * |(α • A z).det|
  rw [norm_smul,mul_pow,det_scale,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hz.2 (sq_nonneg _)

theorem conformal_scale (hf : DifferentiableAt ℂ f β) :
    ‖fderiv ℝ f β‖ ^ 2 ≤ |(fderiv ℝ f β).det| := by
  rw [fderiv_eq_wirtingerPartsCLM,hf.conjWirtingerDeriv_eq_zero]
  have h := wirtinger_distortion (wirtingerDeriv f β 1) 0
    (show (0:ℝ≥0) < 1 from zero_lt_one) (by simp)
  simpa using h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by simp))

theorem conformal_pre {C : ℝ} (hg : ∀ L : Set ℂ, IsBounded L → Controlled C L g)
    (hc : ContDiff ℝ 1 f) (hf : Differentiable ℂ f) (hi : Injective f)
    (hn : ∀ x, deriv f x ≠ 0) (hb : IsBounded K) : Controlled C K (g ∘ f) := by
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  let T : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have ht : IsCompact (closure (T : Set ℂ)) := isBounded_ball.isCompact_closure
  obtain ⟨U,A,hs,hg',hj,hw,hm,hC,hd⟩ := hg _ (ht.image hc.continuous).isBounded
  have hmap : MapsTo f T U := fun _ h => hs (mem_image_of_mem f (subset_closure h))
  have hdet (x) : (fderiv ℝ f x).det ≠ 0 := (analytic_det (hf x) (hn x)).ne'
  have he := (hm.mono_measure (Measure.restrict_mono hs le_rfl)).comp_fderiv_restrict_of_isCompact
    isOpen_univ hc.contDiffOn hi.injOn (fun x _ => hdet x) ht (subset_univ _)
  refine ⟨T,_,hr,hg'.comp hc.continuous.continuousOn hmap,hj.comp hi.injOn hmap,
    hw.comp_contDiffOn_diffeo hc.contDiffOn hi.injOn (fun x _ => hdet x) hmap,
    he.mono_measure (Measure.restrict_mono subset_closure le_rfl),hC,?_⟩
  have hae := ae_restrict_comp_of_differentiableOn volume T.isOpen
    (hc.differentiable one_ne_zero).differentiableOn hi.injOn (fun x _ => hdet x) hmap hd
  filter_upwards [hae] with z hz
  refine ⟨hz.1.comp z ((hc.differentiable one_ne_zero) z).hasFDerivAt,?_⟩
  rw [ContinuousLinearMap.det_comp,abs_mul,← mul_assoc]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul hz.2 (conformal_scale (hf z)) (sq_nonneg _) (by positivity)

end LeanLibrary.Surgery
