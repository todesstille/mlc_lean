module

public import LeanLibrary.ComplexDynamics.DbarTransport.Pullback

/-! DbarTransport — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

theorem integrable_pullback (h : ConformalOn f Ω Δ)
    (hw : HasWeakConjWirtingerDerivOn volume Δ F G)
    {B : ℂ → ℂ} (hb : HasWeakConjWirtingerDerivOn volume Ω (F ∘ f) B) :
    IntegrableOn G (Δ : Set ℂ) ↔
      IntegrableOn (fun z => B z * deriv f z) (Ω : Set ℂ) := by
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    h.source.measurableSet
    (fun z hz => ((h.analytic z hz).differentiableAt.restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt) h.bijective.injOn G
  rw [h.bijective.image_eq] at hi
  refine hi.trans (integrable_congr ?_)
  filter_upwards [hb.ae_eq (pullback h hw),ae_restrict_mem h.source.measurableSet] with z hz he
  rw [hz,determinant (h.analytic z he).differentiableAt,real_smul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

/-- The L² mass is an equality even when infinite. -/
theorem square_mass (h : ConformalOn f Ω Δ)
    (hw : HasWeakConjWirtingerDerivOn volume Δ F G)
    {B : ℂ → ℂ} (hb : HasWeakConjWirtingerDerivOn volume Ω (F ∘ f) B) :
    (∫⁻ z in (Δ : Set ℂ), ‖G z‖ₑ ^ 2) = ∫⁻ z in (Ω : Set ℂ), ‖B z‖ₑ ^ 2 := by
  rw [← h.bijective.image_eq,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    h.source.measurableSet
    (fun z hz => ((h.analytic z hz).differentiableAt.restrictScalars ℝ
      ).hasFDerivAt.hasFDerivWithinAt) h.bijective.injOn]
  apply lintegral_congr_ae
  filter_upwards [hb.ae_eq (pullback h hw),ae_restrict_mem h.source.measurableSet] with z hz he
  rw [hz,determinant (h.analytic z he).differentiableAt,← ofReal_norm,
    ← ofReal_norm,norm_mul,Complex.norm_conj,
    ENNReal.ofReal_mul (norm_nonneg _),mul_pow,ENNReal.ofReal_pow (norm_nonneg _)]

end LeanLibrary.DbarTransport
