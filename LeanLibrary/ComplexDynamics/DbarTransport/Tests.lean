module

public import LeanLibrary.ComplexDynamics.GreenTransport.Result

/-! Conformal pullback of a locally integrable distributional Wirtinger equation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

theorem real_gradient (φ : TestFunction Ω ℝ ⊤) (z : ℂ) :
    2 * conjWirtingerDeriv (fun y => (φ y : ℂ)) z 1 = gradient φ z := by
  rw [conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv
    (φ.contDiff.differentiable (by simp) _),show I • (1:ℂ) = I from mul_one I,
    mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  have he := LeanLibrary.WeakGreenPairing.decomposition φ z (1:ℂ)
  simpa only [real_smul,smul_eq_mul,mul_one] using he.symm

theorem complex_gradient (φ : TestFunction Ω ℂ ⊤) (z : ℂ) :
    2 * conjWirtingerDeriv φ z 1 =
      gradient (TestFunction.postcompCLM reCLM φ) z +
        I * gradient (TestFunction.postcompCLM imCLM φ) z := by
  let a := TestFunction.postcompCLM reCLM φ
  let b := TestFunction.postcompCLM imCLM φ
  have he : ⇑φ = (fun y => (a y : ℂ)) + I • (fun y => (b y : ℂ)) := by
    funext y
    simp only [a,b,TestFunction.postcompCLM_apply,comp_apply,Pi.add_apply,Pi.smul_apply,
      reCLM_apply,imCLM_apply,smul_eq_mul]
    rw [mul_comm I,Complex.re_add_im]
  have ha : DifferentiableAt ℝ (fun y => (a y : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (a.contDiff.differentiable (by simp) _)
  have hb : DifferentiableAt ℝ (fun y => (b y : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (b.contDiff.differentiable (by simp) _)
  rw [he,conjWirtingerDeriv_add ha (hb.const_smul I),conjWirtingerDeriv_const_smul,
    add_apply,smul_apply,smul_eq_mul,mul_add,real_gradient,
    mul_left_comm (2:ℂ) I,real_gradient]

theorem integrable_test (hf : LocallyIntegrableOn F Ω volume)
    (φ : TestFunction Ω ℝ ⊤) :
    IntegrableOn (fun z => gradient φ z • F z) (Ω : Set ℂ) := by
  have hs : tsupport (gradient φ) ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    exact by_contra (fun he => hz (gradient_of_notMem_tsupport he))
  exact (hf.integrable_smul_left_of_hasCompactSupport
    (φ.contDiff.continuous_gradient (by simp)) φ.hasCompactSupport.gradient
    (hs.trans φ.tsupport_subset)).integrableOn

end LeanLibrary.DbarTransport
