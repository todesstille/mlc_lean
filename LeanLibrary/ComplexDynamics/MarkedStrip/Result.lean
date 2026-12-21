module

public import LeanLibrary.ComplexDynamics.MarkedStrip.Physical

/-! Marked inverse coordinates and the strip geometry of Inou–Shishikura, Proposition 5.6. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedStrip

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.AttractingSector
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g j φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

/-- Estimates and containments are in the infinity coordinate. The
parametrization in the original plane is physical j. -/
structure Strip (f j : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ j target
  injective : InjOn j target
  marked : j 1 = 27
  add : ∀ w ∈ target, F f (j w) = j (w+1)
  wedge : ∀ w : ℂ, 1 < w.re → w.re < 2 → j w ∈ W f
  bounded : ∀ w ∈ target, w.re ≤ 2 → |w.im| ≤ 13 → ‖j w - 27‖ < 233
  sides : ∀ w ∈ target, w.re ≤ 2 → 2 < |w.im| →
    0.58 * (j w - 27).re < |(j w - 27).im| ∧ 0 < (j w - 27).im * w.im

theorem strip_geometry (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j) :
    Strip f j :=
  ⟨hj.analytic, inverse_inj hj, normalize hg hj,fun _ hw => translate hf hg hj hw,
    fun _ hw hu => strip_wedge hf hg hj hw hu,fun _ hw => critical_window hg hj hw,
    fun _ hw => strip_ends hg hj hw⟩

/-- A common physical version of the inverse Abel coordinate. -/
structure Parametrization (f Y : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ Y target
  injective : InjOn Y target
  marked : Y 1 = criticalValue
  add : ∀ w ∈ target, f (Y w) = Y (w+1)
  domain : ∀ {φ}, Represents f φ → MapsTo Y target (φ '' domainV)
  small : ∀ w ∈ target, Y w ≠ 0 ∧ ‖Y w‖ < 0.172
  ends : ∀ w ∈ target, 4/27 ≤ ‖Y w‖ * (1 + ‖w‖) ∧ ‖Y w‖ * (1 + ‖w‖) ≤ 8/3

theorem physical_param (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j) :
    Parametrization f (physical j) :=
  ⟨physical_analytic hj,physical_inj hj,physical_mark hg hj,fun _ hw => physical_step hf hg hj hw,
    fun h _ hw => physical_mem h hj hw,fun _ hw => physical_bound hj hw,
    fun _ hw => physical_growth hg hj hw⟩

theorem parabolic_strip (hf : f ∈ baseClass) :
    ∃ g j, Tilted f g ∧ Inverse g j ∧ Strip f j ∧ Parametrization f (physical j) := by
  obtain ⟨g,hg⟩ := exists_tilted hf
  obtain ⟨j,hj⟩ := inverse_exists hf hg
  exact ⟨g,j,hg,hj,strip_geometry hf hg hj,physical_param hf hg hj⟩

end LeanLibrary.MarkedStrip
