module

public import LeanLibrary.ComplexDynamics.DbarTransport.Tests

/-! DbarTransport — Distribution. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

theorem test (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (φ : TestFunction Ω ℂ ⊤) :
    (∫ z in (Ω : Set ℂ), (2 * conjWirtingerDeriv φ z 1) * F z) =
      -(2:ℂ) * ∫ z in (Ω : Set ℂ), φ z * G z := by
  let a := TestFunction.postcompCLM reCLM φ
  let b := TestFunction.postcompCLM imCLM φ
  have he (z : ℂ) : φ z * G z = a z • G z + I * (b z • G z) := by
    simp only [a,b,TestFunction.postcompCLM_apply,comp_apply,reCLM_apply,imCLM_apply,real_smul]
    rw [← mul_assoc,← add_mul,mul_comm I,Complex.re_add_im]
  have hi (z : ℂ) : 2 * conjWirtingerDeriv φ z 1 * F z =
      gradient a z • F z + I * (gradient b z • F z) := by
    rw [complex_gradient,add_mul,mul_assoc]
    rfl
  have ha := integrable_test h.locallyIntegrableOn a
  have hb := integrable_test h.locallyIntegrableOn b
  have hu : IntegrableOn (fun z => a z • G z) (Ω : Set ℂ) :=
    (a.integrable_smul h.locallyIntegrableOn_deriv).integrableOn
  have hv : IntegrableOn (fun z => b z • G z) (Ω : Set ℂ) :=
    (b.integrable_smul h.locallyIntegrableOn_deriv).integrableOn
  simp_rw [hi,he]
  rw [integral_add ha (hb.const_mul I),integral_const_mul,
    integral_add hu (hv.const_mul I),integral_const_mul,
    LeanLibrary.WeakGreenPairing.smooth_pair h a,LeanLibrary.WeakGreenPairing.smooth_pair h b,
    smul_eq_mul,smul_eq_mul]
  ring

theorem of_real_tests (hf : LocallyIntegrableOn F Ω volume)
    (hg : LocallyIntegrableOn G Ω volume)
    (h : ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ z in (Ω : Set ℂ), gradient φ z * F z) =
        -(2:ℂ) * ∫ z in (Ω : Set ℂ), (φ z : ℂ) * G z) :
    HasWeakConjWirtingerDerivOn volume Ω F G := by
  rw [hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance,hf,hg,?_⟩
  intro φ
  have h₁ : ∀ z ∉ (Ω : Set ℂ), gradient φ z * F z = 0 := by
    intro z hz
    rw [gradient_of_notMem_tsupport (show z ∉ tsupport φ from
      fun ht => hz (φ.tsupport_subset ht)),zero_mul]
  have h₂ : ∀ z ∉ (Ω : Set ℂ), (φ z : ℂ) * G z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from
      fun ht => hz (φ.tsupport_subset ht)),ofReal_zero,zero_mul]
  have he := h φ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂] at he
  have hi : Integrable (fun z => I • (lineDeriv ℝ φ z I • F z)) volume :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hf φ I).smul I
  rw [← integral_smul,← integral_add (integrable_lineDeriv_smul_of_locallyIntegrableOn hf φ 1) hi]
  simp_rw [← LeanLibrary.WeakGreenPairing.decomposition φ,real_smul,smul_eq_mul]
  exact he

end LeanLibrary.DbarTransport
