module

public import LeanLibrary.ComplexDynamics.MarkedStrip.Wedge

/-! Excluding the central cone for both infinite ends of the strip. -/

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

theorem central_direction (hz : 0 ≤ z.re) (hy : |z.im| ≤ 0.58 * z.re)
    (hu : 0.045 ≤ u.re) (hv : |u.im| ≤ 0.571 * u.re) :
    |(u*z).im| ≤ 2 * (u*z).re := by
  have hp : 0 ≤ u.re := by linarith
  have hh : |u.im*z.im| ≤ 0.571 * u.re * (0.58 * z.re) := by
    rw [abs_mul]
    gcongr
  rw [mul_im,mul_re]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hz]
  linarith [mul_le_mul_of_nonneg_left hy hp,mul_le_mul_of_nonneg_right hv hz,
    (abs_le.mp hh).2,mul_nonneg hp hz]

theorem central_mean (hg : Tilted f g) (hz : z ∈ AttractingSector.inner)
    (hy : |(z-27).im| ≤ 0.58 * (z-27).re) (q : ℂ) :
    ∃ v : ℂ, |v.im| ≤ 2 * v.re ∧ (v*q).re = ((g z - 1) * q).re := by
  have hs : Convex ℝ AttractingSector.inner := (wing_convex _).inter (wing_convex _)
  have ha := (wing_coord hg upper_direction).mono
    (show AttractingSector.inner ⊆ wing upper from inter_subset_left)
  by_cases hn : z = 27
  · exact ⟨0,by simp,by simp [hn,hg.marked]⟩
  obtain ⟨x,hx,he⟩ := projected_mean hs ha
    (show (27:ℂ) ∈ AttractingSector.inner from ⟨vertex _,vertex _⟩) hz hn ((z-27)*q)
  rw [hg.marked,← mul_assoc ((g z-1)/(z-27)),div_mul_cancel₀ _ (sub_ne_zero.mpr hn),
    ← mul_assoc] at he
  have ht := wing_deep upper_direction hx.1
  have hb := wing_deep lower_direction hx.2
  exact ⟨_,central_direction (by linarith [abs_nonneg (z-27).im]) hy
    (hg.real upper_direction ht) (abs_le.mpr ⟨by linarith [hg.top ht],hg.bottom hb⟩),he⟩

theorem central_image (hg : Tilted f g) (hy : |(z-27).im| ≤ 0.58 * (z-27).re) :
    |(g z).im| ≤ 2 * ((g z).re - 1) := by
  have hx : 0 ≤ (z-27).re := by linarith [abs_nonneg (z-27).im]
  have hp := mul_le_mul_of_nonneg_left upper_direction.lo hx
  have hz : z ∈ AttractingSector.inner :=
    ⟨upper_iff.mpr (by linarith [(abs_le.mp hy).1]),lower_iff.mpr (by linarith [(abs_le.mp hy).2])⟩
  obtain ⟨u,hu,he⟩ := central_mean hg hz hy (2+I)
  obtain ⟨v,hv,hf⟩ := central_mean hg hz hy (2-I)
  norm_num [mul_re] at he hf
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hu).2]⟩

end LeanLibrary.MarkedStrip
