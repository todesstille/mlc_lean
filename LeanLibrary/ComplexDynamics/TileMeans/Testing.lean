module

public import LeanLibrary.ComplexDynamics.TileMeans.Average

/-! TileMeans — Testing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TileMeans

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

open LeanLibrary.PeriodIntegrals

open TopologicalSpace TauCeti
variable {u : ℂ → ℝ} {a : ℂ}

abbrev Probe := TestFunction (⊤ : Opens ℂ) ℝ ⊤

theorem unit_probe : ∃ φ : Probe, (∫ x, φ x) = 1 := by
  let c : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  exact ⟨⟨c.normed volume,c.contDiff_normed,c.hasCompactSupport_normed,subset_univ _⟩,
    c.integral_normed⟩

theorem probe_derivative (φ : Probe) (a : ℂ) :
    Integrable (fun z => lineDeriv ℝ φ z a) ∧ (∫ z, lineDeriv ℝ φ z a) = 0 := by
  constructor
  · have he (z : ℂ) : lineDeriv ℝ φ z a = fderiv ℝ φ z a :=
      (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv
    simp_rw [he]
    exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_left (g:=fun A : ℂ →L[ℝ] ℝ => A a) rfl)
  · have h := (hasWeakLineDerivOn_const (μ:=volume) (v:=a) (1:ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simpa using h

theorem shifted_test (h : HasWeakLineDerivOn volume ⊤ F B a) (φ : Probe) (z : ℂ) :
    (∫ w, lineDeriv ℝ φ w a • F (z+w)) = -∫ w, φ w • B (z+w) := by
  let ψ : Probe := ⟨fun w => φ (w-z),φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z),subset_univ _⟩
  have he (w : ℂ) : lineDeriv ℝ ψ (z+w) a = lineDeriv ℝ φ w a := by
    change deriv (fun t : ℝ => φ (z+w+t • a-z)) 0 = _
    simp_rw [show ∀ t : ℝ, z+w+t • a-z = w+t • a by intro;abel]
    rfl
  have ho (w : ℂ) : ψ (z+w) = φ w := by
    change φ (z+w-z) = _
    rw [add_sub_cancel_left]
  have hw := h.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  rw [← integral_add_left_eq_self (fun w => lineDeriv ℝ ψ w a • F w) z,
      ← integral_add_left_eq_self (fun w => ψ w • B w) z] at hw
  simpa only [he,ho] using hw

end LeanLibrary.TileMeans
