module

public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Result
public import TauCeti.Analysis.Complex.Wirtinger.Mollification
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! Uniform and strong interior approximation for the distributional dbar equation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InteriorDbar

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open scoped Convolution ComplexConjugate
variable {U W Ω : Opens ℂ} {F G : ℂ → ℂ}

def smooth (φ : ContDiffBump (0:ℂ)) (F : ℂ → ℂ) : ℂ → ℂ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

theorem smooth_bar (h : HasWeakConjWirtingerDerivOn volume U F G)
    (hf : LocallyIntegrable F) (φ : ContDiffBump (0:ℂ)) (x : ℂ)
    (hc : closedBall x φ.rOut ⊆ U) :
    conjWirtingerDeriv (smooth φ F) x 1 = smooth φ G x := by
  have he := h.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul
  simp only [neg_smul,two_smul ℂ] at he
  unfold smooth
  rw [← convolution_flip (g := F),← convolution_flip (g := G)]
  refine conjWirtingerDeriv_convolution_right_of_integral_eq (Ω := U) hf
    (fun ψ => ?_) (φ.normed volume) φ.contDiff_normed φ.hasCompactSupport_normed x ?_
  · simpa only [neg_smul,two_smul ℝ] using he ψ
  intro y hy
  rw [φ.tsupport_normed_eq,mem_closedBall,dist_zero_right] at hy
  apply hc
  simpa only [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg] using hy

theorem cut (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (hs : U ≤ Ω) :
    HasWeakConjWirtingerDerivOn volume U ((U : Set ℂ).indicator F)
      ((U : Set ℂ).indicator G) := by
  have he (f : ℂ → ℂ) : f =ᵐ[volume.restrict (U : Set ℂ)] (U : Set ℂ).indicator f := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    exact (indicator_of_mem hz f).symm
  exact ((h.mono hs).congr_ae (he F)).congr_ae_deriv (he G)

end LeanLibrary.InteriorDbar
