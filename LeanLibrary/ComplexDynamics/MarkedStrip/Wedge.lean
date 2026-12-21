module

public import LeanLibrary.ComplexDynamics.AttractingSector.Result

/-! Two supporting wedges of the fundamental strip at the critical value. -/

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

/-- Cartesian descriptions of the open outer sector and the closed inner sector. -/
def outerRay (z : ℂ) := 0 < z.re * upper.re + |z.im| / 2
def innerRay (z : ℂ) := 0 ≤ z.re * upper.re - |z.im| / 2

def W (f : ℂ → ℂ) := {z : ℂ | outerRay (z-27) ∧ ¬ innerRay (z - F f 27)}

theorem inside_left (hg : Tilted f g) (hz : z ∈ sector) (hw : 1 < (g z).re) :
    outerRay (z-27) := by
  by_contra h
  have hn : (z-27).re * upper.re + |(z-27).im| / 2 ≤ 0 := not_lt.mp h
  have hp := le_abs_self (z-27).im
  have hq := neg_le_abs (z-27).im
  rcases hz with h|h
  · have hh := upper_iff.mp h
    obtain ⟨x,hx,he⟩ := wing_re hg upper_direction h
    rw [mul_re] at he
    obtain ⟨hx',hy'⟩ := boundary_scalar (x := (z-27).re) (y := (z-27).im)
      (by linarith) (by linarith) (hg.top hx) (hg.real upper_direction hx) (by linarith)
    rw [hx',hy',mul_zero,mul_zero] at he
    linarith
  · have hh := lower_iff.mp h
    obtain ⟨x,hx,he⟩ := wing_re hg lower_direction h
    rw [mul_re] at he
    obtain ⟨hx',hy'⟩ := boundary_scalar (u := conj (deriv g x)) (x := (z-27).re)
      (y := -(z-27).im) (by linarith) (by linarith)
      (by rw [conj_im,conj_re];linarith [hg.bottom hx]) (hg.real lower_direction hx)
      (by rw [conj_im,conj_re];linarith)
    rw [hx',neg_eq_zero.mp hy',mul_zero,mul_zero] at he
    linarith

theorem step_inner (hf : f ∈ baseClass) : F f 27 ∈ AttractingSector.inner := by
  have h {e : ℂ} (he : Direction e) : F f 27 ∈ wing e := by
    have hu : 12.5 < (27 * conj e).re := deep_inside _ (wing_deep he (vertex e))
    exact show (27 * conj e).re ≤ (F f 27 * conj e).re by
      linarith [(ExteriorStep.advance hf he hu.le).1]
  exact ⟨h upper_direction,h lower_direction⟩

theorem forward_inner (hz : z ∈ AttractingSector.inner) (hw : innerRay (w-z)) : w ∈ AttractingSector.inner := by
  have hp := le_abs_self (w-z).im
  have hq := neg_le_abs (w-z).im
  unfold innerRay at hw
  have ha := upper_iff.mp hz.1
  have hb := lower_iff.mp hz.2
  exact ⟨upper_iff.mpr (by rw [show w-27 = (w-z)+(z-27) by abel,add_re,add_im];linarith),
    lower_iff.mpr (by rw [show w-27 = (w-z)+(z-27) by abel,add_re,add_im];linarith)⟩

theorem projected_inner (hg : Tilted f g) (hz : z ∈ AttractingSector.inner)
    (hw : innerRay (w-z)) : (g z).re ≤ (g w).re := by
  have hm := forward_inner hz hw
  unfold innerRay at hw
  rcases le_total 0 (w-z).im with h|h
  · obtain ⟨x,hx,he⟩ := wing_mean hg lower_direction hm.2 hz.2 1
    rw [mul_one,mul_one,mul_re,sub_re (g w)] at he
    rw [abs_of_nonneg h] at hw
    linarith [inner_scalar h hw (hg.bottom hx) (hg.real lower_direction hx)]
  · obtain ⟨x,hx,he⟩ := wing_mean hg upper_direction hm.1 hz.1 1
    rw [mul_one,mul_one,mul_re,sub_re (g w)] at he
    rw [abs_of_nonpos h] at hw
    have hh := inner_scalar (u := conj (deriv g x)) (neg_nonneg.mpr h) hw
      (by rw [conj_im,conj_re];linarith [hg.top hx]) (hg.real upper_direction hx)
    rw [conj_re,conj_im] at hh
    linarith

theorem strip_wedge (hf : f ∈ baseClass) (hg : Tilted f g) (hj : Inverse g j)
    (hw : 1 < w.re) (hw' : w.re < 2) : j w ∈ W f := by
  have hm : w ∈ target := hw.le
  have hh := hj.right hm
  refine ⟨inside_left hg (hj.maps hm) (by rwa [hh]),fun h => ?_⟩
  have hi := projected_inner hg (step_inner hf) h
  have ha := (sector_step hf hg (z := 27) (Or.inl (vertex _))).2
  rw [ha,hg.marked,hh,add_re,one_re] at hi
  linarith

end LeanLibrary.MarkedStrip
