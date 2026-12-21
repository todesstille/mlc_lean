module

public import LeanLibrary.ComplexDynamics.PeriodDefect.Lines

/-! PeriodDefect — Result. -/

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

theorem exact_mean (hM : 0 < M.re) (g : Deck F M L)
    (h : HasWeakFDerivOn volume ⊤ F E) :
    Repeats M (bar E) ∧ (∫ z in tile M, bar E z) = (Real.pi:ℂ)*(L-M) := by
  have hw (v : ℂ) := hasWeakFDerivOn_iff.mp h v
  obtain ⟨ha,he⟩ := line_data hM g (hw 1)
  obtain ⟨hb,hf⟩ := line_data hM g (hw I)
  constructor
  · intro k
    filter_upwards [ha k,hb k] with z h₁ h₂
    rw [bar,bar,h₁,h₂]
  · have hi (v : ℂ) := local_on (locallyIntegrableOn_univ.mp
      (hasWeakLineDerivOn_iff_testFunction.mp (hw v)).2.2.1) (tile_bounded M)
    unfold bar
    rw [integral_smul,integral_add (hi 1) (show IntegrableOn (fun z => I • E z I) (tile M) volume from Integrable.smul I (hi I)),integral_smul,he,hf]
    exact linear_defect hM L

/-- The area and summation part of the proof of Proposition 2.2.
Only the geometric inputs on the sheets remain, given a weak derivative
on the lifted plane. -/
theorem sum_sheets [Countable ι] (g : Deck A M L) (hM : 0 < M.re) (hL : 0 < L.re)
    (h : HasWeakFDerivOn volume ⊤ (⇑A) E)
    (hs : Separate M D) (hm : ∀ i, MeasurableSet (D i))
    (hb : ∀ i, Bornology.IsBounded (D i)) (hu : Supported M D (bar E))
    {C w : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hd : ∀ i, ‖∫ z in D i, bar E z‖ ≤ C * w * √(area (A '' D i) * area (D i))) :
    LeanLibrary.MarkedLogTransfer.Pair L M (4*C^2*w^2) := by
  obtain ⟨hp,he⟩ := exact_mean hM g h
  have hh := bar_local h
  exact comparison g hM hL hs hm hp (local_on hh (tile_bounded M))
    (fun i => local_on hh (hb i)) hu he hc hw hd

end LeanLibrary.PeriodDefect
