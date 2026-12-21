module

public import LeanLibrary.ComplexDynamics.SheetPacking.Result

/-! Uniform smoothing and convergence of the two directional derivative costs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSmoothing







open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Convolution ComplexConjugate
open LeanLibrary.InteriorDbar LeanLibrary.PeriodTiles LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect
variable {K : Set ℂ} {F : ℂ → ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

/-- Both real directional costs. Only local integrability is used. -/
def density (E : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℝ := ‖E z 1‖ + ‖E z I‖

theorem nonneg (E : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : 0 ≤ density E z :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem direction_local (h : HasWeakFDerivOn volume ⊤ F E) (v : ℂ) :
    LocallyIntegrable (fun z => E z v) :=
  locallyIntegrableOn_univ.mp
    (hasWeakLineDerivOn_iff_testFunction.mp (hasWeakFDerivOn_iff.mp h v)).2.2.1

theorem local_density (h : HasWeakFDerivOn volume ⊤ F E) :
    LocallyIntegrable (density E) :=
  locallyIntegrable_iff.mpr fun _ hk =>
    ((direction_local h 1).integrableOn_isCompact hk).norm.add
      ((direction_local h I).integrableOn_isCompact hk).norm

theorem repeats {M L : ℂ} (hM : 0 < M.re) (g : Deck F M L)
    (h : HasWeakFDerivOn volume ⊤ F E) :
    ∀ k, ∀ᵐ z : ℂ, density E (z+shift M k) = density E z := by
  intro k
  have he (v : ℂ) := (line_data hM g (hasWeakFDerivOn_iff.mp h v)).1 k
  filter_upwards [he 1,he I] with z h₁ h₂
  unfold density
  rw [h₁,h₂]

theorem smooth_line (h : HasWeakFDerivOn volume ⊤ F E) (hf : Continuous F)
    (φ : ContDiffBump (0:ℂ)) (hd : ContDiff ℝ 1 (smooth φ F)) (z v : ℂ) :
    fderiv ℝ (smooth φ F) z v = smooth φ (fun w => E w v) z := by
  rw [← ((hd.differentiable one_ne_zero) z).lineDeriv_eq_fderiv]
  unfold smooth
  rw [← convolution_flip (g:=F),← convolution_flip (g:=fun w => E w v)]
  exact (hasWeakFDerivOn_iff.mp h v).lineDeriv_convolution_right hf.locallyIntegrable _
    φ.contDiff_normed φ.hasCompactSupport_normed z (fun _ _ => mem_univ _)

end LeanLibrary.LiftSmoothing
