module

public import LeanLibrary.ComplexDynamics.DbarTransport.Push

/-! DbarTransport — Change. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

theorem determinant {z : ℂ} (hd : DifferentiableAt ℂ f z) :
    |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
  rw [fderiv_eq_wirtingerPartsCLM,LeanLibrary.Beltrami.wirtinger_det,
    hd.conjWirtingerDeriv_eq_zero,hd.wirtingerDeriv_eq_fderiv,fderiv_apply_one_eq_deriv,
    zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _)]

theorem locally (h : ConformalOn f Ω Δ) (hf : LocallyIntegrableOn F Δ volume) :
    LocallyIntegrableOn (F ∘ f) Ω volume := by
  rw [locallyIntegrableOn_iff h.source.isLocallyClosed]
  intro K hs hk
  have hc := hk.image_of_continuousOn (h.analytic.continuousOn.mono hs)
  have he := hf.integrableOn_compact_subset ((h.bijective.mapsTo.mono_left hs).image_subset) hc
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hk.measurableSet
    (fun z hz => ((h.analytic z (hs hz)).differentiableAt.restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt) (h.bijective.injOn.mono hs)] at he
  have hn : ∀ z ∈ K, ‖deriv f z‖^2 ≠ 0 :=
    fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (h.regular z (hs hz)))
  have ht := he.continuousOn_smul (((h.analytic.deriv.continuousOn.mono hs).norm.pow 2
    ).inv₀ hn) hk
  apply ht.congr_fun _ hk.measurableSet
  intro z hz
  simp only [Pi.inv_apply,Pi.pow_apply,determinant (h.analytic z (hs hz)).differentiableAt,
    inv_smul_smul₀ (hn z hz),comp_apply]

theorem area_change (h : ConformalOn f Ω Δ) (F : ℂ → ℂ) :
    (∫ z in (Δ : Set ℂ), F z) =
      ∫ z in (Ω : Set ℂ), |(fderiv ℝ f z).det| • F (f z) := by
  rw [← h.bijective.image_eq,integral_image_eq_integral_abs_det_fderiv_smul volume
    h.source.measurableSet
    (fun z hz => ((h.analytic z hz).differentiableAt.restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt) h.bijective.injOn]

theorem weight_change (h : ConformalOn f Ω Δ) (φ : TestFunction Ω ℝ ⊤)
    (ψ : TestFunction Δ ℂ ⊤) (he : ∀ z ∈ (Ω : Set ℂ), ψ (f z) * deriv f z = φ z)
    (G : ℂ → ℂ) :
    (∫ z in (Δ : Set ℂ), ψ z * G z) =
      ∫ z in (Ω : Set ℂ), (φ z : ℂ) * (conj (deriv f z) * G (f z)) := by
  rw [area_change h]
  apply setIntegral_congr_fun h.source.measurableSet
  intro z hz
  dsimp only
  rw [determinant (h.analytic z hz).differentiableAt,real_smul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← he z hz]
  ring

end LeanLibrary.DbarTransport
