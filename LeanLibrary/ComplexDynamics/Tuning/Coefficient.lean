module

public import LeanLibrary.ComplexDynamics.Tuning.Motion
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! Pulling back the complex structure of a local quadratic conjugacy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

theorem off_point (a : ℂ) : ∀ᵐ z ∂volume, z ≠ a := by
  simp [ae_iff]

theorem quadratic_ae {P : ℂ → Prop} (c : ℂ) (h : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z ∂volume, P (quadraticMap c z) := by
  have hh (L : ℂ → ℝ) (hc : Continuous L) (hl : ∀ z, L (-z) = -L z) :
      ∀ᵐ z ∂volume, 0 < L z → P (quadraticMap c z) := by
    have ho : IsOpen {z | 0 < L z} := isOpen_lt continuous_const hc
    apply (ae_restrict_iff' ho.measurableSet).mp
    refine ae_restrict_comp_of_differentiableOn volume ho
      ((differentiable_quadraticMap c).restrictScalars ℝ).differentiableOn ?_ ?_ (mapsTo_univ _ _)
      (ae_restrict_of_ae h)
    · intro a ha b hb he
      change 0 < L a at ha
      change 0 < L b at hb
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
        (show a^2 + c = b^2 + c from he)) with he | rfl
      · exact he
      rw [hl] at ha
      linarith
    · intro a ha
      have hn : a ≠ 0 := by
        rintro rfl
        have h0 := hl 0
        rw [neg_zero] at h0
        change 0 < L 0 at ha
        linarith
      exact (analytic_det (differentiable_quadraticMap c a) (by simp [hn])).ne'
  filter_upwards [hh re continuous_re neg_re,hh im continuous_im neg_im,
    hh (fun z => -z.re) continuous_re.neg (by simp),
    hh (fun z => -z.im) continuous_im.neg (by simp),off_point 0] with z h₁ h₂ h₃ h₄ hz
  by_contra hn
  exact hz (Complex.ext (by simp; linarith [mt h₁ hn,mt h₃ hn]) (by simp; linarith [mt h₂ hn,mt h₄ hn]))

def coefficient (K : Set ℂ) (f : ℂ → ℂ) := K.indicator (second f / first f)

theorem measurable_coefficient (h : IsCompact K) (f : ℂ → ℂ) :
    Measurable (coefficient K f) :=
  ((measurable_coeffs f).2.div (measurable_coeffs f).1).indicator h.measurableSet

theorem coefficient_data (h : PlaneQC H) (hk : IsCompact K) :
    ∃ k : ℝ≥0, k < 1 ∧ ∃ R : ℝ, Data (coefficient K H) k R ∧
      ∀ᵐ z ∂volume, z ∈ K →
        HasFDerivAt (⇑H) (wirtingerPartsCLM (first H z) (second H z)) z ∧
          coefficient K H z * first H z = second H z := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have ht : 1 ≤ 2*C := by linarith
  let k : ℝ≥0 := ⟨1-(2*C)⁻¹,sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)⟩
  have hn : k < 1 := sub_lt_self (1:ℝ) (inv_pos.mpr (by linarith))
  obtain ⟨R,hr⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨V,A,hv,_,_,_,_,_,hd⟩ := (hb _ hk.isBounded).1
  have he : ∀ᵐ z ∂volume, z ∈ K →
      HasFDerivAt (⇑H) (wirtingerPartsCLM (first H z) (second H z)) z ∧
        ‖second H z‖ ≤ (k:ℝ)*‖first H z‖ := by
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp hd] with z hz
    intro hz'
    obtain ⟨ha,hb'⟩ := hz (hv hz')
    have hh := ha.differentiableAt.hasFDerivAt
    refine ⟨?_, local_dilatation H.continuous (h.direct _ _ rfl) hh hC (ha.fderiv.symm ▸ hb')⟩
    rw [fderiv_eq_wirtingerPartsCLM] at hh
    exact hh
  refine ⟨k,hn,R,⟨(measurable_coefficient hk _).aestronglyMeasurable,?_,
    .of_forall fun z hz => indicator_of_notMem (mt (fun h => hr h) hz) _⟩,?_⟩
  · filter_upwards [he] with z hz
    by_cases hm : z ∈ K
    · rw [coefficient,indicator_of_mem hm,Pi.div_apply,norm_div]
      by_cases h' : first H z = 0
      · simp [h']
      exact (div_le_iff₀ (norm_pos_iff.mpr h')).mpr (hz hm).2
    · simp [coefficient,hm]
  · filter_upwards [he] with z hz
    intro hm
    refine ⟨(hz hm).1,?_⟩
    rw [coefficient,indicator_of_mem hm,Pi.div_apply]
    by_cases ha : first H z = 0
    · have h' := (hz hm).2
      simp [ha] at h'
      simp [h']
    exact div_mul_cancel₀ _ ha

theorem ratio_chain {a b d e l m : ℂ} (hl : l ≠ 0) (hm : m ≠ 0)
    (h : (wirtingerPartsCLM d e).comp (wirtingerPartsCLM l 0) =
      (wirtingerPartsCLM m 0).comp (wirtingerPartsCLM a b)) :
    e/d * conj l = b/a * l := by
  have he (z : ℂ) : z*l*d + conj z * conj l * e = (z*a + conj z*b)*m := by
    simpa only [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,
      mul_zero,add_zero,map_mul] using DFunLike.congr_fun h z
  have h₁ := he 1
  have h₂ := he I
  simp only [map_one,one_mul] at h₁
  rw [conj_I] at h₂
  have h₃ : l*d - conj l*e = (a-b)*m := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination h₂
  have ha : l*d = a*m := by linear_combination (h₁+h₃)/2
  have hb : conj l*e = b*m := by linear_combination (h₁-h₃)/2
  by_cases hn : a = 0
  · have hd : d = 0 := (mul_eq_zero.mp (ha.trans (by simp [hn]))).resolve_left hl
    simp [hn,hd]
  have hd : d ≠ 0 := fun h' => mul_ne_zero hn hm (ha.symm.trans (by rw [h',mul_zero]))
  field_simp
  linear_combination a * hb - b * ha

theorem conjugacy_preserves (h : PlaneQC H) (he : Straightens (quadraticMap c) (filled c) d H) :
    Preserved c (coefficient (filled c) H) := by
  obtain ⟨_,_,_,_,hd⟩ := coefficient_data h (filled_compact c)
  obtain ⟨U,hu,hi,hf⟩ := he.conjugates
  filter_upwards [hd,quadratic_ae c hd,off_point 0,off_point (H.symm 0)] with z hz hz' hn hm
  have hiff : quadraticMap c z ∈ filled c ↔ z ∈ filled c :=
    LeanLibrary.TrappedReturn.filled_iter_iff c z 1
  by_cases hk : z ∈ filled c
  · obtain ⟨ha,_⟩ := hz hk
    obtain ⟨hb,_⟩ := hz' (hiff.mpr hk)
    have heq : H ∘ quadraticMap c =ᶠ[𝓝 z] quadraticMap d ∘ H :=
      eventually_of_mem (hu.mem_nhds (hi hk)) hf
    have eq := (hb.comp z (quadratic_derivative _ _)).unique
      (((quadratic_derivative d _).comp z ha).congr_of_eventuallyEq heq)
    have hm' : H z ≠ 0 := fun h' => hm ((H.symm_apply_apply _).symm.trans (congrArg H.symm h'))
    rw [coefficient,indicator_of_mem (hiff.mpr hk),indicator_of_mem hk,Pi.div_apply,Pi.div_apply]
    exact ratio_chain (by simp [hn]) (by simp [hm']) eq
  · simp [coefficient,hiff,hk]

end LeanLibrary.Tuning
