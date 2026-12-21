module

public import LeanLibrary.ComplexDynamics.TiltedFatou.Size

/-! Normalized attracting coordinate on the two tilted half-planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TiltedFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- The same normalized function on both half-planes, including the
intersection. Quantitative inequalities are for the inner part of each. -/
structure Tilted (f g : ℂ → ℂ) : Prop where
  marked : g 27 = 1
  abel : ∀ {e}, Direction e → IsAbelFatouCoordOn (F f) g (Golusin.half e 12.5)
  real : ∀ {e}, Direction e → ∀ {z}, z ∈ deep e → 0.045 ≤ (deriv g z).re
  slope : ∀ {e}, Direction e → ∀ {z}, z ∈ deep e → |(deriv g z).im| ≤ 0.72 * (deriv g z).re
  size : ∀ {e}, Direction e → ∀ {z}, z ∈ deep e →
    0.056 ≤ ‖deriv g z‖ ∧ ‖deriv g z‖ ≤ 0.22 ∧ (f ∈ analyticClass → ‖deriv g z‖ ≤ 0.165)
  top : ∀ {z}, z ∈ deep upper → -0.571 * (deriv g z).re ≤ (deriv g z).im
  bottom : ∀ {z}, z ∈ deep (conj upper) → (deriv g z).im ≤ 0.571 * (deriv g z).re

theorem tilted_coord (hf : f ∈ baseClass) (hc : CriticalCoordinate f Φ) :
    Tilted f (coord f Φ) :=
  ⟨coord_marked hf hc,fun he => half_abel hf hc he,
    fun he _ hz => derivative_re hf hc he hz,fun he _ hz => derivative_ratio hf hc he hz,
    fun he _ hz => derivative_size hf hc he hz,fun hz => upper_slope hf hc hz,
    fun hz => lower_slope hf hc hz⟩

theorem exists_tilted (hf : f ∈ baseClass) : ∃ g, Tilted f g := by
  obtain ⟨Φ,hc⟩ := critical_fatou hf
  exact ⟨_,tilted_coord hf hc⟩

end LeanLibrary.TiltedFatou
