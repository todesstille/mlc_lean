module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Rickman

/-! Dirichlet pullback bound for an injective map of bounded distortion.
The area formula is used on a conull subset only. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

/-- Pointwise bounded distortion, with the classical differential specified
almost everywhere. The integral bound is derived below. -/
def DistortionOn (f : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (V : Opens ℂ) (k : ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict (V : Set ℂ),
    HasFDerivAt f (D z) z ∧ ‖D z‖ ^ 2 ≤ k * |(D z).det|

variable {k : ℝ}

theorem DistortionOn.regular_set (hd : DistortionOn f D V k) :
    ∃ S : Set ℂ, S ⊆ V ∧ MeasurableSet S ∧ volume.restrict (V : Set ℂ) = volume.restrict S ∧
      ∀ z ∈ S, HasFDerivAt f (D z) z ∧ ‖D z‖ ^ 2 ≤ k * |(D z).det| := by
  let B := {z | ¬ (z ∈ V → HasFDerivAt f (D z) z ∧ ‖D z‖ ^ 2 ≤ k * |(D z).det|)}
  have hb : volume B = 0 := ae_iff.mp ((ae_restrict_iff' V.isOpen.measurableSet).mp hd)
  let N := toMeasurable volume B
  have hn : volume N = 0 := (measure_toMeasurable B).trans hb
  refine ⟨(V : Set ℂ) \ N,sdiff_subset,V.isOpen.measurableSet.diff (measurableSet_toMeasurable _ _),
    Measure.restrict_congr_set ?_,fun z hz => ?_⟩
  · have h : ∀ᵐ z : ℂ, z ∉ N := by simpa [ae_iff] using hn
    filter_upwards [h] with z hz
    exact ⟨fun hm => ⟨hm,hz⟩,fun hm => hm.1⟩
  · exact (not_not.mp (mt (subset_toMeasurable volume B (a := z)) hz.2)) hz.1

def pull (f : ℂ → ℂ) (D A : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) := (A (f z)).comp (D z)

theorem pull_measurable (hc : ContinuousOn f V)
    (hd : AEStronglyMeasurable D (volume.restrict V)) (ha : Measurable A) :
    AEStronglyMeasurable (pull f D A) (volume.restrict V) := by
  have h := (ha.comp_aemeasurable (hc.aestronglyMeasurable (μ:=volume) V.isOpen.measurableSet).aemeasurable)
  have hc' : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => p.1.comp p.2) := by fun_prop
  exact (hc'.measurable.comp_aemeasurable (h.prodMk hd.aemeasurable)).aestronglyMeasurable

theorem pull_bound (hk : 0 ≤ k) (hd : DistortionOn f D V k) (hi : InjOn f V)
    (hm : MapsTo f V U) (A : ℂ → ℂ →L[ℝ] ℂ) :
    ∫⁻ z in V, ‖pull f D A z‖ₑ ^ 2 ≤ ENNReal.ofReal k * ∫⁻ z in U, ‖A z‖ₑ ^ 2 := by
  obtain ⟨S,hs,hS,hv,hr⟩ := hd.regular_set
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz => (hr z hz).1.hasFDerivWithinAt) (hi.mono hs) (fun w => ‖A w‖ₑ ^ 2)
  rw [hv]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set
    (show f '' S ⊆ U from (hm.mono_left hs).image_subset)) _)
  rw [h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun z hz => ?_
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  calc ‖pull f D A z‖ ^ 2
    _ ≤ (‖A (f z)‖ * ‖D z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2
    _ = ‖A (f z)‖^2 * ‖D z‖^2 := mul_pow _ _ _
    _ ≤ ‖A (f z)‖^2 * (k * |(D z).det|) := mul_le_mul_of_nonneg_left (hr z hz).2 (sq_nonneg _)
    _ = _ := by ring

theorem pull_L2_bound (hk : 0 ≤ k) (hd : DistortionOn f D V k) (hi : InjOn f V)
    (hc : ContinuousOn f V) (hm : MapsTo f V U)
    (hme : AEStronglyMeasurable D (volume.restrict V)) (ha : Measurable A) :
    eLpNorm (pull f D A) 2 (volume.restrict V) ≤
      ENNReal.ofReal k ^ (1 / 2 : ℝ) * eLpNorm A 2 (volume.restrict U) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (pull_measurable hc hme ha), eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num) (by norm_num) ha.aestronglyMeasurable,ENNReal.toReal_ofNat,← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [ENNReal.rpow_ofNat]
  exact pull_bound hk hd hi hm A

end LeanLibrary.HybridRigidity
