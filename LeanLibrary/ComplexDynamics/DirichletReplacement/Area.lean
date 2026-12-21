module

public import LeanLibrary.ComplexDynamics.TerminalGuarantees.Result
public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Result
public import LeanLibrary.ComplexDynamics.DbarTransport.Result

/-! Part II Lemma 5.1, Sobolev trace replacement on one open cell. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DirichletReplacement

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

theorem derivative (h : ConformalOn f (Ω : Set ℂ) (Δ : Set ℂ))
    (hb : Bornology.IsBounded (Δ : Set ℂ)) :
    MemLp (deriv f) 2 (volume.restrict (Ω : Set ℂ)) ∧
    (∫ z in (Ω : Set ℂ), ‖deriv f z‖ ^ 2) = area Δ := by
  have hd (z) (hz : z ∈ (Ω : Set ℂ)) :=
    ((h.analytic z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt (s:=Ω)
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    h.source.measurableSet hd h.bijective.injOn (fun _ => (1:ℝ))
  have hg := integral_image_eq_integral_abs_det_fderiv_smul volume
    h.source.measurableSet hd h.bijective.injOn (fun _ => (1:ℝ))
  rw [h.bijective.image_eq] at hi hg
  have he : (fun z => |(fderiv ℝ f z).det| • (1:ℝ)) =ᵐ[volume.restrict (Ω : Set ℂ)]
      fun z => ‖deriv f z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem h.source.measurableSet] with z hz
    rw [determinant (h.analytic z hz).differentiableAt,smul_eq_mul,mul_one]
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_congr_ae he] at hg
  refine ⟨?_,hg.symm⟩
  have hm := h.analytic.deriv.continuousOn.aestronglyMeasurable (μ:=volume) h.source.measurableSet
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((hi.mp (integrableOn_const hb.measure_lt_top.ne)).congr he)

theorem cauchy {μ : Measure ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ z, f z * g z ∂μ‖ ≤ √((∫ z, ‖f z‖^2 ∂μ)*(∫ z, ‖g z‖^2 ∂μ)) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun z => ‖f z‖) (g:=fun z => ‖g z‖)
    (ae_of_all _ (fun z => norm_nonneg _)) (ae_of_all _ (fun z => norm_nonneg _))
    (by simpa using hf.norm) (by simpa using hg.norm)
  rw [Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _)),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa only [norm_mul,Real.rpow_two] using hi

end LeanLibrary.DirichletReplacement
