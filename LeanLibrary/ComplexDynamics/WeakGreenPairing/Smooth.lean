module

public import LeanLibrary.ComplexDynamics.ConformalEnergy.Result

/-! Weak Wirtinger integration by parts for all zero-trace Sobolev tests. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WeakGreenPairing

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open scoped ComplexConjugate RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {u g : ℂ → E} {Ω : Opens ℂ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open LeanLibrary.DiskTrace

open LeanLibrary.ConformalEnergy

theorem components (z : ℂ) :
    (↑⟪z, (1 : ℂ)⟫ : ℂ) + I * (↑⟪z, I⟫ : ℂ) = z := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.inner_apply]
  change ((1 * conj z).re : ℂ) + I * ((I * conj z).re : ℂ) = z
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

omit [CompleteSpace E] in
theorem decomposition (φ : TestFunction Ω ℝ ⊤) (z : ℂ) (a : E) :
    gradient φ z • a = lineDeriv ℝ φ z 1 • a + I • (lineDeriv ℝ φ z I • a) := by
  have hd := φ.contDiff.differentiable (by simp) z
  rw [hd.lineDeriv_eq_fderiv,hd.lineDeriv_eq_fderiv,← inner_gradient_left,← inner_gradient_left]
  conv_lhs => rw [← components (gradient φ z),add_smul,mul_smul]
  simp

omit [CompleteSpace E] in
theorem smooth_pair (h : HasWeakConjWirtingerDerivOn volume Ω u g)
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ z in (Ω : Set ℂ), gradient φ z • u z) =
      -(2 : ℂ) • ∫ z in (Ω : Set ℂ), φ z • g z := by
  have h₁ : ∀ z ∉ (Ω : Set ℂ), gradient φ z • u z = 0 := by
    intro z hz
    rw [gradient_of_notMem_tsupport (show z ∉ tsupport φ from fun h' => hz (φ.tsupport_subset h')), zero_smul]
  have h₂ : ∀ z ∉ (Ω : Set ℂ), φ z • g z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun h' => hz (φ.tsupport_subset h')),zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  simp_rw [decomposition φ]
  have hi : Integrable (fun z => I • (lineDeriv ℝ φ z I • u z)) volume :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ I).smul I
  rw [integral_add (integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ 1)
    hi,
    integral_smul]
  exact h.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ

end LeanLibrary.WeakGreenPairing
