module

public import LeanLibrary.ComplexDynamics.DbarTransport.Change

/-! DbarTransport — Pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DbarTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.GreenTransport LeanLibrary.ConformalPullback
open scoped ComplexConjugate
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}

/-- Pullback of a distributional dbar equation. All data are local,
with no boundary assumption and no full differentiability premise. -/
theorem pullback (h : ConformalOn f Ω Δ) (hw : HasWeakConjWirtingerDerivOn volume Δ F G) :
    HasWeakConjWirtingerDerivOn volume Ω (F ∘ f)
      (fun z => conj (deriv f z) * G (f z)) := by
  refine of_real_tests (locally h hw.locallyIntegrableOn) ?_ ?_
  · rw [locallyIntegrableOn_iff h.source.isLocallyClosed]
    intro K hs hk
    have hc : ContinuousOn (fun z => conj (deriv f z)) K :=
      Complex.continuous_conj.comp_continuousOn (h.analytic.deriv.continuousOn.mono hs)
    exact IntegrableOn.continuousOn_mul hc
      ((locally h hw.locallyIntegrableOn_deriv).integrableOn_compact_subset hs hk) hk
  intro φ
  obtain ⟨ψ,he⟩ := push_test h φ
  rw [← weight_change h φ ψ he G,← test hw ψ,area_change h]
  apply setIntegral_congr_fun h.source.measurableSet
  intro z hz
  dsimp only [comp_apply]
  rw [← push_density h φ ψ he hz,real_smul,real_smul]
  ring

theorem integral_pullback (h : ConformalOn f Ω Δ)
    (hw : HasWeakConjWirtingerDerivOn volume Δ F G)
    {B : ℂ → ℂ} (hb : HasWeakConjWirtingerDerivOn volume Ω (F ∘ f) B) :
    (∫ z in (Δ : Set ℂ), G z) = ∫ z in (Ω : Set ℂ), B z * deriv f z := by
  rw [area_change h]
  apply integral_congr_ae
  filter_upwards [hb.ae_eq (pullback h hw),ae_restrict_mem h.source.measurableSet] with z hz he
  rw [hz,determinant (h.analytic z he).differentiableAt,real_smul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

end LeanLibrary.DbarTransport
