module

public import LeanLibrary.ComplexDynamics.PhysicalLiftSupport.Result

/-! Part II Lemma 5.1 on a physical period torus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalDirichlet

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

open LeanLibrary.MarkedLogTransfer LeanLibrary.PeriodExtension LeanLibrary.PeriodIntegrals
open LeanLibrary.DirichletReplacement LeanLibrary.TileMeans
variable {ι : Type*} {D : ι → Set ℂ} {M L : ℂ} {B : ℝ} {E : ℂ → ℂ →L[ℝ] ℂ}

/-- Each physical cell can use its own conformal coordinates and
independently chosen scalar extensions of the two trace components. -/
def Budget (F : ℂ → ℂ) (D : ι → Set ℂ) (b : ℝ) :=
  ∃ e : ι → ℝ, Summable e ∧ ∑' i, e i ≤ b ∧
    ∀ i, ∃ (Ω : Opens ℂ) (f : ℂ → ℂ) (v w : W1p volume Ω 2),
      ConformalOn f (Ω : Set ℂ) (D i) ∧ Extends (F ∘ f) v w ∧ energy v w ≤ e i

theorem single {K : Set ℂ} (h : ConformalOn f (Ω : Set ℂ) K)
    (hb : Bornology.IsBounded K) (he : HasWeakFDerivOn volume ⊤ F E)
    (ht : Extends (F ∘ f) a b) (hc : energy a b ≤ B) :
    0 ≤ B ∧ ‖∫ z in K, bar E z‖ ≤ √(B/2 * area K) := by
  let Δ : Opens ℂ := ⟨K,h.target⟩
  have hg : HasWeakConjWirtingerDerivOn volume Δ F (bar E) := by
    refine (he.mono (show Δ ≤ ⊤ from le_top)).hasWeakConjWirtingerDerivOn.congr_ae_deriv
      (Eventually.of_forall (fun x => ?_))
    simp [bar,Complex.real_smul,mul_add]
  exact ⟨(positive a b).trans hc,(cost (Δ:=Δ) h hb hg ht).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by gcongr : energy a b / 2 ≤ B / 2) (area_nonneg K)))⟩

theorem square (hL : 0 < L.re) (hM : 0 < M.re) (hB : 0 ≤ B)
    (he : ‖(Real.pi:ℂ)*(M-L)‖ ≤ √((B*M.re/2)*(2*Real.pi*L.re))) :
    Pair L M (B/Real.pi) := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,norm_sub_rev] at he
  have ht := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
  refine ⟨hL,hM,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < Real.pi^2 by positivity)
  rw [show Real.pi^2*(B/Real.pi*L.re*M.re) = B*M.re/2*(2*Real.pi*L.re) by
    field_simp]
  exact ht

end LeanLibrary.PhysicalDirichlet
