module

public import LeanLibrary.ComplexDynamics.PeriodDefect.Drift

/-! PeriodDefect — Lines. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodDefect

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

open LeanLibrary.TileMeans
variable {E : ℂ → ℂ →L[ℝ] ℂ}

theorem line_data (hM : 0 < M.re) (g : Deck F M L)
    (h : HasWeakLineDerivOn volume ⊤ F B a) :
    Repeats M B ∧ (∫ z in tile M, B z) = (2*Real.pi*M.re) • linear M L a := by
  let T := linear M L
  have hc : HasWeakFDerivOn volume ⊤ T (fun _ => T) := by
    have hh := ContDiffOn.hasWeakFDerivOn_fderiv (μ:=volume) (Ω:=⊤)
      (show ContDiffOn ℝ 1 T (↑(⊤ : Opens ℂ)) from T.contDiff.contDiffOn)
    simpa only [show fderiv ℝ T = fun _ => T from funext fun _ => T.fderiv] using hh
  have hd := h.sub (hasWeakFDerivOn_iff.mp hc a)
  have he := derivative_repeats (defect_periodic hM g) hd
  refine ⟨fun k => (he k).mono (fun z hz => sub_left_inj.mp hz),?_⟩
  have ht := weak_mean hM hd
    (fun k => Eventually.of_forall (defect_periodic hM g k)) he
  have hg := locallyIntegrableOn_univ.mp (hasWeakLineDerivOn_iff_testFunction.mp h).2.2.1
  have hs : IntegrableOn (fun _ => T a) (tile M) :=
    local_on continuous_const.locallyIntegrable (tile_bounded _)
  rw [Pi.sub_def,integral_sub (local_on hg (tile_bounded _)) hs,sub_eq_zero,setIntegral_const,
    measureReal_def,volume_tile,ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht

/-- Weak antiholomorphic derivative in the normalization of TauCeti. -/
def bar (E : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) := (2:ℝ)⁻¹ • (E z 1 + I • E z I)

theorem bar_local (h : HasWeakFDerivOn volume ⊤ F E) : LocallyIntegrable (bar E) := by
  have he (v : ℂ) := locallyIntegrableOn_univ.mp
    (hasWeakLineDerivOn_iff_testFunction.mp (hasWeakFDerivOn_iff.mp h v)).2.2.1
  exact locallyIntegrable_iff.mpr fun K hk => Integrable.smul (2:ℝ)⁻¹
    (Integrable.add ((he 1).integrableOn_isCompact hk)
      (Integrable.smul I ((he I).integrableOn_isCompact hk)))

theorem linear_defect (hM : 0 < M.re) (L : ℂ) :
    (2:ℝ)⁻¹ • ((2*Real.pi*M.re) • linear M L 1 + I • ((2*Real.pi*M.re) • linear M L I)) =
      (Real.pi:ℂ)*(L-M) := by
  simp only [linear_apply,one_re,I_re,ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,
    Complex.real_smul,smul_eq_mul]
  push_cast
  have hn : (M.re:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end LeanLibrary.PeriodDefect
