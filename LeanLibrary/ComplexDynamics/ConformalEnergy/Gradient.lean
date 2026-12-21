module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Localization
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! ConformalEnergy — Gradient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConformalEnergy

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open LeanLibrary.ConformalPullback LeanLibrary.Beltrami
variable {f : ℂ → ℂ} {Δ Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

open LeanLibrary.DiskTrace

theorem scale (A : ℂ →L[ℝ] ℝ) {a : ℂ} (ha : a ≠ 0) :
    ‖A.comp (wirtingerPartsCLM a 0)‖ = ‖A‖ * ‖a‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    simp only [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,mul_zero,add_zero,smul_eq_mul]
    refine (A.le_opNorm _).trans ?_
    rw [norm_mul,mul_comm ‖z‖,mul_assoc]
  rw [← le_div_iff₀ (norm_pos_iff.mpr ha)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hh := (A.comp (wirtingerPartsCLM a 0)).le_opNorm (z/a)
  rw [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_zero,add_zero,
    smul_eq_mul,div_mul_cancel₀ _ ha,norm_div] at hh
  exact hh.trans (le_of_eq (by ring))

theorem density (h : ConformalOn f Ω Δ) (φ : TestFunction Δ ℝ ⊤) (hx : x ∈ Ω) :
    ‖fderiv ℝ (pull h φ) x‖ ^ 2 = |(fderiv ℝ f x).det| * ‖fderiv ℝ φ (f x)‖ ^ 2 := by
  have hf := (h.analytic x hx).differentiableAt
  have he : ⇑(pull h φ) =ᶠ[𝓝 x] (φ ∘ f) := by
    filter_upwards [h.source.mem_nhds hx] with z hz using pull_apply h φ hz
  rw [he.fderiv_eq,fderiv_comp _ (φ.contDiff.differentiable (by simp) _)
    (hf.restrictScalars ℝ),fderiv_eq_wirtingerPartsCLM (f := f),
    hf.conjWirtingerDeriv_eq_zero,hf.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv,
    zero_apply,scale _ (h.regular x hx),wirtinger_det,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,abs_of_nonneg (sq_nonneg _),mul_pow,mul_comm]

theorem test_energy (φ : TestFunction Ω ℝ ⊤) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ z in (Ω : Set ℂ), ‖fderiv ℝ φ z‖ ^ 2 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,W1p.gradient_ofTestFunctionₗ]
  apply integral_congr_ae
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [hx,norm_gradient_eq_norm_fderiv]

theorem invariance (h : ConformalOn f Ω Δ) (φ : TestFunction Δ ℝ ⊤) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (pull h φ))‖ =
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume Δ 2 φ)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [test_energy,test_energy,← h.bijective.image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume h.source.measurableSet
      (fun z hz => ((h.analytic z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
      h.bijective.injOn]
  exact setIntegral_congr_fun h.source.measurableSet (fun z hz => density h φ hz)

end LeanLibrary.ConformalEnergy
