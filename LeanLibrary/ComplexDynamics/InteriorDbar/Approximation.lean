module

public import LeanLibrary.ComplexDynamics.InteriorDbar.Bump
public import TauCeti.Analysis.Complex.Wirtinger.Mollification
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-! InteriorDbar — Approximation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InteriorDbar

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open scoped Convolution ComplexConjugate
variable {U W Ω : Opens ℂ} {F G : ℂ → ℂ}

/-- Only the antiholomorphic derivative needs to be locally integrable.
No assumption on the complementary distributional derivative. -/
theorem approximate (h : HasWeakConjWirtingerDerivOn volume Ω F G)
    (hf : ContinuousOn F Ω) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (u n)) ∧
      TendstoUniformlyOn u F atTop K ∧
      Tendsto (fun n => ∫⁻ z in K, ‖conjWirtingerDeriv (u n) z 1 - G z‖ₑ)
        atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hi⟩ := hk.exists_cthickening_subset_open Ω.isOpen hs
  let V : Opens ℂ := ⟨thickening δ K, isOpen_thickening⟩
  have h₀ : (V : Set ℂ) ⊆ cthickening δ K := thickening_subset_cthickening _ _
  have h₁ : K ⊆ (V : Set ℂ) := self_subset_thickening hδ _
  let f := (V : Set ℂ).indicator F
  let g := (V : Set ℂ).indicator G
  have hcut : HasWeakConjWirtingerDerivOn volume V f g := cut h (h₀.trans hi)
  have hF : Integrable f :=
    ((h.locallyIntegrableOn.integrableOn_compact_subset hi hk.cthickening).mono_set h₀
      ).integrable_indicator V.isOpen.measurableSet
  have hG : Integrable g :=
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hi hk.cthickening).mono_set h₀
      ).integrable_indicator V.isOpen.measurableSet
  let φ : ℕ → ContDiffBump (0:ℂ) := ContDiffBump.shrinking (half_pos hδ)
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
  refine ⟨fun n => smooth (φ n) f,fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hF.locallyIntegrable,?_,?_⟩
  · have hc : UniformContinuousOn f (thickening δ K) :=
      ((hk.cthickening.uniformContinuousOn_of_continuous (hf.mono hi)).mono h₀).congr
        (fun z hz => (indicator_of_mem hz F).symm)
    exact (ContDiffBump.tendstoUniformlyOn_normed_convolution ht hδ hc
      hF.aestronglyMeasurable).congr_right (fun z hz => indicator_of_mem (h₁ hz) F)
  refine (tendsto_setLIntegral_enorm_normed_convolution_sub ht hG.locallyIntegrable hk
    ).congr (fun n => lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  have hr : (φ n).rOut < δ := by
    simp only [φ,ContDiffBump.rOut_shrinking]
    exact (div_le_self (half_pos hδ).le (by simp : (1:ℝ) ≤ n+1)).trans_lt (half_lt_self hδ)
  have hb : closedBall z (φ n).rOut ⊆ V :=
    fun x hx => mem_thickening_iff.mpr ⟨z,hz,(mem_closedBall.mp hx).trans_lt hr⟩
  rw [smooth_bar hcut hF.locallyIntegrable (φ n) z hb,
    show g z = G z from indicator_of_mem (h₁ hz) G]
  rfl

end LeanLibrary.InteriorDbar
