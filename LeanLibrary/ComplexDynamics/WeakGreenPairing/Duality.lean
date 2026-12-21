module

public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Smooth

/-! WeakGreenPairing — Duality. -/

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

theorem pairing_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] E →L[ℝ] E)
    (A : W1p volume Ω p →L[ℝ] Lp F p (volume.restrict (Ω : Set ℂ)))
    (hu : MemLp u q (volume.restrict (Ω : Set ℂ))) :
    Continuous (fun w => ∫ z in (Ω : Set ℂ), B (A w z) (u z)) := by
  let L := B.lpPairing (volume.restrict (Ω : Set ℂ)) p q
  refine ((L.flip (hu.toLp u)).continuous.comp A.continuous).congr ?_
  intro w
  rw [Function.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with z hz
  rw [hz]

/-- Integration by parts with a Sobolev test. Both the coefficient and
its weak derivative only need to lie in the dual Lebesgue space. -/
theorem by_parts (h : HasWeakConjWirtingerDerivOn volume Ω u g)
    (hu : MemLp u q (volume.restrict (Ω : Set ℂ)))
    (hg : MemLp g q (volume.restrict (Ω : Set ℂ)))
    {w : W1p volume Ω p} (hw : w ∈ w1p0Submodule volume Ω p) :
    (∫ z in (Ω : Set ℂ), W1p.gradient w z • u z) =
      -(2 : ℂ) • ∫ z in (Ω : Set ℂ), W1p.value w z • g z := by
  have ha : Continuous (fun w : W1p volume Ω p =>
      ∫ z in (Ω : Set ℂ), W1p.gradient w z • u z) := by
    simpa only [W1p.gradientL_apply,ContinuousLinearMap.lsmul_apply] using
      pairing_continuous (p := p) (ContinuousLinearMap.lsmul ℝ ℂ) W1p.gradientL hu
  have hb : Continuous (fun w : W1p volume Ω p =>
      ∫ z in (Ω : Set ℂ), W1p.value w z • g z) := by
    simpa only [W1p.valueL_apply,ContinuousLinearMap.lsmul_apply] using
      pairing_continuous (p := p) (ContinuousLinearMap.lsmul ℝ ℝ) W1p.valueL hg
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq ha
    (continuous_const.smul hb : Continuous (fun w : W1p volume Ω p =>
      -(2 : ℂ) • ∫ z in (Ω : Set ℂ), W1p.value w z • g z))) ?_ hw
  intro φ
  simp only [Set.mem_ofPred_eq,W1p.gradient_ofTestFunctionₗ]
  refine Eq.trans ?_ ((smooth_pair h φ).trans ?_)
  · apply integral_congr_ae
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) p φ] with x hx
    rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [testFunctionLp_apply_ae (mu := volume) p φ] with x hx
  rw [W1p.value_ofTestFunctionₗ,hx]

end LeanLibrary.WeakGreenPairing
