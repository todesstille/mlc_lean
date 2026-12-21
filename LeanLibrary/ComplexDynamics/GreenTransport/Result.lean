module

public import LeanLibrary.ComplexDynamics.GreenTransport.Image
public import TauCeti.Analysis.Green.IndexOne

/-! GreenTransport — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Green Bornology LeanLibrary.Beltrami
open scoped ComplexConjugate
variable {Ω : Opens ℂ} {F G l : ℂ → ℂ} {U K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem green (h : Positive γ a b) (hl : AnalyticOnNhd ℂ l (hull γ a b))
    (hi : InjOn l (inside γ a b)) (hs : l '' hull γ a b ⊆ Ω)
    (hf : ContinuousOn F Ω) (hg : HasWeakConjWirtingerDerivOn volume Ω F G) :
    (∫ z in l '' inside γ a b, G z) =
      (2*I)⁻¹ * ∫ t in a..b, F (l (γ t)) * (deriv l (γ t) * deriv γ t) := by
  rw [weak_image h hl hi hs hf hg,inv_mul_cancel_left₀ (by simp)]

theorem sobolev (h : Positive γ a b) (hl : AnalyticOnNhd ℂ l (hull γ a b))
    (hi : InjOn l (inside γ a b)) (hs : l '' hull γ a b ⊆ Ω)
    (hf : ContinuousOn F Ω) {D : ℂ → ℂ →L[ℝ] ℂ}
    (hd : HasWeakFDerivOn volume Ω F D) :
    (∫ z in l '' inside γ a b, (2:ℂ)⁻¹ * (D z 1 + I * D z I)) =
      (2*I)⁻¹ * ∫ t in a..b, F (l (γ t)) * (deriv l (γ t) * deriv γ t) :=
  green h hl hi hs hf hd.hasWeakConjWirtingerDerivOn

theorem direct (h : Positive γ a b) (hs : hull γ a b ⊆ Ω)
    (hf : ContinuousOn F Ω) (hg : HasWeakConjWirtingerDerivOn volume Ω F G) :
    (∫ z in inside γ a b, G z) =
      (2*I)⁻¹ * ∫ t in a..b, F (γ t) * deriv γ t := by
  simpa using green (l := id) h (fun _ _ => analyticAt_id)
    (injOn_id _) (by simpa using hs) hf hg

end LeanLibrary.GreenTransport
