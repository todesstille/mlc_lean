module

public import LeanLibrary.ComplexDynamics.DirichletReplacement.Energy
public import LeanLibrary.ComplexDynamics.WeakGreenPairing.Result
public import LeanLibrary.ComplexDynamics.DbarTransport.Result

/-! DirichletReplacement — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DirichletReplacement

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Real
open LeanLibrary.DbarTransport LeanLibrary.ConformalPullback LeanLibrary.WeakGreenPairing
open LeanLibrary.PeriodTiles LeanLibrary.PeriodDefect
variable {Ω Δ : Opens ℂ} {F G f g : ℂ → ℂ}
variable {a b v w : W1p volume Ω 2}

/-- The extension is given by two scalar Sobolev functions. The trace
condition is intrinsic and does not impose any boundary regularity. -/
def Extends (F : ℂ → ℂ) (a b : W1p volume Ω 2) :=
  ∃ v w : W1p volume Ω 2, pair v w =ᵐ[volume.restrict (Ω : Set ℂ)] F ∧
    v-a ∈ w1p0Submodule volume Ω 2 ∧ w-b ∈ w1p0Submodule volume Ω 2

theorem replacement (h : ConformalOn f (Ω : Set ℂ) (Δ : Set ℂ))
    (hb : Bornology.IsBounded (Δ : Set ℂ))
    (hw : HasWeakConjWirtingerDerivOn volume Δ F G) (ht : Extends (F ∘ f) a b) :
    (∫ z in (Δ : Set ℂ), G z) = ∫ z in (Ω : Set ℂ), dbar a b z * deriv f z := by
  obtain ⟨v,w,he,hv,hw'⟩ := ht
  have hh := DbarTransport.pullback h hw
  rw [integral_pullback h hw hh]
  exact WeakGreenPairing.replace hh he h.analytic.deriv.differentiableOn (derivative h hb).1 hv hw'

theorem cost (h : ConformalOn f (Ω : Set ℂ) (Δ : Set ℂ))
    (hb : Bornology.IsBounded (Δ : Set ℂ))
    (hw : HasWeakConjWirtingerDerivOn volume Δ F G) (ht : Extends (F ∘ f) a b) :
    ‖∫ z in (Δ : Set ℂ), G z‖ ≤ √(energy a b / 2 * area Δ) := by
  rw [replacement h hb hw ht]
  obtain ⟨hd,he⟩ := derivative h hb
  obtain ⟨ht',hf⟩ := estimate a b
  refine (cauchy ht' hd).trans (Real.sqrt_le_sqrt ?_)
  rw [he]
  exact mul_le_mul_of_nonneg_right hf (area_nonneg _)

end LeanLibrary.DirichletReplacement
