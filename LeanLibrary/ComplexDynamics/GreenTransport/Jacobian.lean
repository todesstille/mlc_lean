module

public import LeanLibrary.ComplexDynamics.GreenTransport.Smooth
public import TauCeti.Analysis.Green.IndexOne

/-! GreenTransport — Jacobian. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Green Bornology LeanLibrary.Beltrami
open scoped ComplexConjugate
variable {Ω : Opens ℂ} {F G l : ℂ → ℂ} {U K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem chain {z : ℂ} (hl : DifferentiableAt ℂ l z) (hf : DifferentiableAt ℝ F (l z)) :
    conjWirtingerDeriv (F ∘ l) z 1 =
      conj (deriv l z) * conjWirtingerDeriv F (l z) 1 := by
  rw [conjWirtingerDeriv_eq_complexAntilinearPart,fderiv_comp _ hf (hl.restrictScalars ℝ),
    hl.fderiv_restrictScalars ℝ,ContinuousLinearMap.complexAntilinearPart_comp_restrictScalars,
    ContinuousLinearMap.comp_apply,← conjWirtingerDeriv_eq_complexAntilinearPart,
    fderiv_apply_one_eq_deriv,conjWirtingerDeriv_apply_eq_conj_smul_apply_one,smul_eq_mul]

theorem jacobian {z : ℂ} (hl : AnalyticAt ℂ l z) (hf : DifferentiableAt ℝ F (l z)) :
    conjWirtingerDeriv (fun w => F (l w) * deriv l w) z 1 =
      |(fderiv ℝ l z).det| • conjWirtingerDeriv F (l z) 1 := by
  have hd := hl.differentiableAt
  have hd' := hl.deriv.differentiableAt
  have he : |(fderiv ℝ l z).det| = ‖deriv l z‖ ^ 2 := by
    rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det,hd.conjWirtingerDeriv_eq_zero,
      hd.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv,zero_apply,norm_zero,
      zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _)]
  change conjWirtingerDeriv (fun w => (F ∘ l) w * deriv l w) z 1 = _
  rw [conjWirtingerDeriv_fun_mul (f := F ∘ l) (g := deriv l)
      (hf.comp z (hd.restrictScalars ℝ)) (hd'.restrictScalars ℝ),
    hd'.conjWirtingerDeriv_eq_zero,smul_zero,zero_add,smul_apply,
    chain hd hf,smul_eq_mul,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,he,
    Complex.real_smul]

theorem image_integral (ho : IsOpen U) (hl : AnalyticOnNhd ℂ l U) (hi : InjOn l U)
    (hf : Differentiable ℝ F) :
    (∫ z in l '' U, conjWirtingerDeriv F z 1) =
      ∫ z in U, conjWirtingerDeriv (fun w => F (l w) * deriv l w) z 1 := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
    (fun z hz => ((hl z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    hi]
  exact setIntegral_congr_fun ho.measurableSet (fun z hz => (jacobian (hl z hz) (hf _)).symm)

end LeanLibrary.GreenTransport
