module

public import LeanLibrary.ComplexDynamics.LiftPassage.NoDeck

/-! Uniqueness of the lifted coordinate on overlaps of adjacent strips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

/-- A strip slightly wider than a period to allow gluing on open overlaps. -/
def slice : Set ℂ := {z | -(1/32) < z.re ∧ z.re < 1+1/32}

theorem slice_strip : slice ⊆ strip := by
  rintro z ⟨hl,hu⟩
  constructor <;> linarith

theorem slice_open : IsOpen slice :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem same_sheet (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hz : z ∈ slice) (hw : w ∈ slice) (he : u n = W w) : z+n = w := by
  have hw' := slice_strip hw
  have hl := m.start.chart.lower hw' c.mem
  have ht := displacement c
  rw [he] at ht
  have hu := norm_sub_norm_le (W w - W z) (n:ℂ)
  rw [norm_natCast] at hu
  have hd := mul_le_mul_of_nonneg_right m.start.slope (norm_nonneg (w-z))
  have hr : (n:ℝ)*7/10 ≤ w.re-z.re := by
    have hc := (abs_le.mp ((abs_re_le_norm _).trans (m.start.chart.chord w hw' z c.mem))).2
    have ha := (abs_le.mp ((abs_re_le_norm _).trans ht)).1
    simp only [sub_re,natCast_re] at hc ha
    linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hn : n = 0
  · rw [hn,c.init] at he
    simpa [hn] using m.start.chart.injective c.mem hw' he
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hh : n < 2 := by
    have h' : (n:ℝ) < 2 := by linarith [hz.1,hw.2]
    exact_mod_cast h'
  have h₁ : n = 1 := by omega
  subst n
  norm_num at ht hu hr
  have hs : z ∈ seam := by
    have hc := (abs_le.mp ((abs_re_le_norm _).trans (m.start.chart.chord w hw' z c.mem))).2
    have ha := (abs_le.mp ((abs_re_le_norm _).trans ht)).1
    simp only [sub_re,one_re] at hc ha
    exact seam_iff.mpr ⟨by linarith [hz.1],by linarith [hw.2]⟩
  have hv := c.orbit 0 (by decide)
  rw [c.init,← m.start.chart.conjugates _ hs] at hv
  rw [Nat.cast_one]
  exact m.start.chart.injective (seam_strip hs).2 hw' (hv.symm.trans he)

theorem single_return (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ)+loss ≤ a⁻¹.re) (hz : z ∈ slice) (hw : w ∈ slice)
    (hv : u n ∈ regularSet a) (hw' : W w ∈ regularSet a) (hs : s ≠ 0)
    (he : tau a s (u n) = tau a s (W w)) : z+n = w := by
  obtain ⟨k,hk⟩ := (deck m.input.nonzero hs hv hw').mp he
  rw [no_deck m c hn (slice_strip hw) hk] at hk
  exact same_sheet m c hz hw (by simpa using hk)

end LeanLibrary.LiftPassage
