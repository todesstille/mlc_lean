module

public import LeanLibrary.ComplexDynamics.MarkedStrip.Central

/-! The upper and lower ends occupy opposite sectors. -/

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

theorem left_im (hg : Tilted f g) (hz : z ∈ sector) (hx : (z-27).re < 0) :
    (0 < (z-27).im ∧ 0 < (g z).im) ∨ ((z-27).im < 0 ∧ (g z).im < 0) := by
  have hn : (z-27).re * upper.re < 0 :=
    mul_neg_of_neg_of_pos hx (by linarith [upper_direction.lo])
  rcases hz with h|h
  · have hh := upper_iff.mp h
    obtain ⟨hp,hq⟩ := left_upper h (fun k => by linarith [lower_iff.mp k])
    obtain ⟨x,hx,he⟩ := wing_im (z := z) hg upper_direction h
    have hc := cross_im hp hq (hg.real upper_direction hx) (hg.slope upper_direction hx)
    rw [← mul_im, he] at hc
    exact Or.inl ⟨hp,by linarith⟩
  · have hh := lower_iff.mp h
    obtain ⟨hp,hq⟩ := left_lower h (fun k => by linarith [upper_iff.mp k])
    obtain ⟨x,hx,he⟩ := wing_im (z := z) hg lower_direction h
    have hc := cross_im (v := -(z-27)) hp (by simpa only [neg_re,abs_neg] using hq)
      (hg.real lower_direction hx) (hg.slope lower_direction hx)
    rw [neg_re] at hc
    rw [mul_im] at he
    exact Or.inr ⟨by linarith,by linarith⟩

theorem end_sign (hg : Tilted f g) (hz : z ∈ sector)
    (hy : 0.58 * (z-27).re < |(z-27).im|) :
    (0 < (z-27).im ∧ 0 < (g z).im) ∨ ((z-27).im < 0 ∧ (g z).im < 0) := by
  rcases lt_or_ge (z-27).re 0 with h|h
  · exact left_im hg hz h
  have hp := mul_nonneg h (by linarith [upper_direction.lo] : 0 ≤ upper.re)
  rcases le_total 0 (z-27).im with k|k
  · rw [abs_of_nonneg k] at hy
    obtain ⟨x,hx,he⟩ := wing_im (z := z) hg upper_direction (upper_iff.mpr (by linarith))
    rw [mul_im] at he
    exact Or.inl ⟨by linarith, by
      linarith [mul_lt_mul_of_pos_left hy (by linarith [hg.real upper_direction hx] :
        0 < (deriv g x).re), mul_le_mul_of_nonneg_right (hg.top hx) h,
        mul_nonneg (by linarith [hg.real upper_direction hx] : 0 ≤ (deriv g x).re) h]⟩
  · rw [abs_of_nonpos k] at hy
    obtain ⟨x,hx,he⟩ := wing_im (z := z) hg lower_direction (lower_iff.mpr (by linarith))
    rw [mul_im] at he
    exact Or.inr ⟨by linarith, by
      linarith [mul_lt_mul_of_pos_left hy (by linarith [hg.real lower_direction hx] :
        0 < (deriv g x).re), mul_le_mul_of_nonneg_right (hg.bottom hx) h,
        mul_nonneg (by linarith [hg.real lower_direction hx] : 0 ≤ (deriv g x).re) h]⟩

theorem strip_ends (hg : Tilted f g) (hj : Inverse g j) (hw : 1 ≤ w.re)
    (hu : w.re ≤ 2) (hi : 2 < |w.im|) :
    0.58 * (j w - 27).re < |(j w - 27).im| ∧ 0 < (j w - 27).im * w.im := by
  have hm : w ∈ target := hw
  have he := hj.right hm
  have hx : 0.58 * (j w - 27).re < |(j w - 27).im| := by
    by_contra! h
    have hh := central_image hg h
    rw [he] at hh
    linarith
  refine ⟨hx,?_⟩
  have hs := end_sign hg (hj.maps hm) hx
  rw [he] at hs
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact mul_pos ha hb
  · exact mul_pos_of_neg_of_neg ha hb

end LeanLibrary.MarkedStrip
