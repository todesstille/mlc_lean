module

public import LeanLibrary.ComplexDynamics.OutletSelectionLimit.Normal

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutletSelectionLimit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutletSelectionLimit
open LeanLibrary.OutgoingRigidity LeanLibrary.AbelSampling LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}
variable {s₀ σ : ℕ → ℕ} {M : ℕ → ℝ} {a₀ : ℕ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.NormalizedTransit
open LeanLibrary.LiftIncrement LeanLibrary.FixedPointSplitting

/-- Shift the right end back to a fixed half-plane. -/
def shifted (a₀ : ℕ → ℂ) (F : ℕ → ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  F n (w + (a₀ n)⁻¹)

structure Range (a₀ : ℕ → ℂ) (M : ℕ → ℝ) (C : ℝ) : Prop where
  grows : Tendsto (fun n => (a₀ n)⁻¹.re) atTop atTop
  room : ∀ᶠ n in atTop, (a₀ n)⁻¹.re + C ≤ M n

theorem Range.slices (d : Range a₀ M C) (j : ℕ) :
    ∀ᶠ n in atTop, MapsTo (fun z => z+(a₀ n)⁻¹) (sliceAt C j) (band (M n)) := by
  filter_upwards [d.room,d.grows.eventually (eventually_ge_atTop ((j:ℝ)+2-C))] with n hn hh z hz
  change 1 ≤ (z+(a₀ n)⁻¹).re ∧ (z+(a₀ n)⁻¹).re ≤ M n
  rw [add_re]
  constructor <;> linarith [hz.1,hz.2]

theorem Range.normal (d : Range a₀ M C)
    (hu : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) (band (M n)) ∧ ∀ z ∈ band (M n), ‖F n z‖ ≤ B) :
    Normal (shifted a₀ F) C B := by
  intro j
  filter_upwards [hu,d.slices j] with n hn hh
  exact ⟨hn.1.comp (fun z _ => analyticAt_id.add analyticAt_const) hh,
    fun _ hz => hn.2 _ (hh hz)⟩

theorem Range.child (d : Range a₀ M C)
    (hi : ∀ᶠ n in atTop, Input (G n) (a₀ n))
    (hu : ∀ᶠ n in atTop, Normalized (G n) (a₀ n) (M n) (F n)) :
    Normal (shifted a₀ F) C 2 ∧ Univalent (shifted a₀ F) C := by
  constructor
  · apply d.normal
    filter_upwards [hi,hu] with n hn hh
    refine ⟨hh.analytic,fun z hz => ?_⟩
    have hc := hh.small _ hz
    rw [norm_mul] at hc
    have hl := (window_bounds hn.window_mem).2.1
    linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (F n z))]
  intro j
  filter_upwards [hu,d.slices j] with n hn hh
  exact hn.univalent.comp (fun _ _ _ _ he => add_right_cancel he) hh

end LeanLibrary.OutletSelectionLimit
