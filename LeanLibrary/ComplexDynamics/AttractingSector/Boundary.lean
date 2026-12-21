module

public import LeanLibrary.ComplexDynamics.AttractingSector.Closed

/-! On the two boundary rays only the vertex maps into the closed target half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AttractingSector

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart
open LeanLibrary.ExteriorStep LeanLibrary.NearParabolicFamily Dynamics
open LeanLibrary.TiltedFatou
open LeanLibrary.CriticalFatou LeanLibrary.CriticalPetal LeanLibrary.AbelContinuation

variable {f g φ h Φ : ℂ → ℂ} {z w t u e : ℂ} {r R : ℝ}

theorem wing_re (hg : Tilted f g) (he : Direction e) (hz : z ∈ wing e) :
    ∃ x ∈ deep e, (deriv g x * (z-27)).re = (g z).re - 1 := by
  obtain ⟨x,hx,heq⟩ := wing_mean hg he hz (vertex e) 1
  rw [mul_one,mul_one,hg.marked,sub_re,one_re] at heq
  exact ⟨x,hx,heq⟩

theorem wing_interior {S : Set ℂ} (hs : wing e ⊆ S)
    (hz : (27 * conj e).re < (z * conj e).re) : z ∈ interior S :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((half_open e (27 * conj e).re).mem_nhds (show z ∈ Golusin.half e (27 * conj e).re from hz))
    (fun w h => hs (le_of_lt (show (27 * conj e).re < (w*conj e).re from h))))

theorem boundary_coords (hz : z ∉ interior sector) :
    (z-27).re * upper.re + (z-27).im / 2 ≤ 0 ∧
    (z-27).re * upper.re - (z-27).im / 2 ≤ 0 := by
  have ha : (z * conj upper).re ≤ (27 * conj upper).re :=
    le_of_not_gt (fun h => hz (wing_interior (subset_union_left (t := wing (conj upper))) h))
  have hb : (z * conj (conj upper)).re ≤ (27 * conj (conj upper)).re :=
    le_of_not_gt (fun h => hz (wing_interior (subset_union_right (s := wing upper)) h))
  rw [← sub_nonpos,← sub_re,← sub_mul,mul_re,conj_re,conj_im,upper_im] at ha
  rw [← sub_nonpos,← sub_re,← sub_mul,starRingEnd_self_apply,mul_re,upper_im] at hb
  constructor <;> linarith

theorem boundary_scalar {x y : ℝ} (hy : 0 ≤ y) (hx : x * upper.re + y/2 ≤ 0)
    (hl : -0.571 * u.re ≤ u.im) (hr : 0.045 ≤ u.re)
    (hh : 0 ≤ u.re*x - u.im*y) : x = 0 ∧ y = 0 := by
  have hu : 0 < upper.re := by linarith [upper_direction.lo]
  have hv : 0 < u.re := by linarith
  have h : 0 ≤ x + 0.571*y := by
    apply nonneg_of_mul_nonneg_right _ hv
    linarith [mul_le_mul_of_nonneg_right hl hy]
  have he : y = 0 := by
    linarith [mul_nonneg h hu.le, mul_le_mul_of_nonneg_right upper_direction.hi hy]
  rw [he] at hx h
  exact ⟨by nlinarith,he⟩

theorem boundary_vertex (hg : Tilted f g) (hz : z ∈ sector) (hn : z ∉ interior sector)
    (ht : 1 ≤ (g z).re) : z = 27 := by
  obtain ⟨hl,hr⟩ := boundary_coords hn
  apply sub_eq_zero.mp
  rcases hz with h|h
  · have hy : 0 ≤ (z-27).im := by linarith [upper_iff.mp h]
    obtain ⟨x,hx,he⟩ := wing_re hg upper_direction h
    rw [mul_re] at he
    obtain ⟨hx',hy'⟩ := boundary_scalar hy hl (hg.top hx)
      (hg.real upper_direction hx) (by linarith)
    exact Complex.ext hx' hy'
  · have hy : 0 ≤ -(z-27).im := by linarith [lower_iff.mp h]
    obtain ⟨x,hx,he⟩ := wing_re hg lower_direction h
    rw [mul_re] at he
    obtain ⟨hx',hy'⟩ := boundary_scalar (u := conj (deriv g x)) hy
      (show (z-27).re * upper.re + -(z-27).im/2 ≤ 0 by linarith)
      (by rw [conj_im,conj_re];linarith [hg.bottom hx]) (hg.real lower_direction hx)
      (by rw [conj_im,conj_re];linarith)
    exact Complex.ext hx' (neg_eq_zero.mp hy')

theorem inner_scalar {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x * upper.re - y/2)
    (hu : u.im ≤ 0.571 * u.re) (hr : 0.045 ≤ u.re) :
    0 ≤ u.re*x - u.im*y := by
  have hp : 0 < upper.re := by linarith [upper_direction.lo]
  have hk : 0.571*y ≤ x := by
    apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right upper_direction.hi hy]
  linarith [mul_le_mul_of_nonneg_right hu hy,mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ u.re)]

theorem inner_image (hg : Tilted f g) (hz : z ∈ inner) : 1 ≤ (g z).re := by
  rcases le_total 0 (z-27).im with h|h
  · obtain ⟨x,hx,he⟩ := wing_re hg lower_direction hz.2
    rw [mul_re] at he
    linarith [inner_scalar h (lower_iff.mp hz.2) (hg.bottom hx) (hg.real lower_direction hx)]
  · obtain ⟨x,hx,he⟩ := wing_re hg upper_direction hz.1
    rw [mul_re] at he
    have hh := inner_scalar (u := conj (deriv g x)) (neg_nonneg.mpr h)
      (show 0 ≤ (z-27).re * upper.re - -(z-27).im/2 by linarith [upper_iff.mp hz.1])
      (by rw [conj_im,conj_re]; linarith [hg.top hx]) (hg.real upper_direction hx)
    rw [conj_re,conj_im] at hh
    linarith

end LeanLibrary.AttractingSector
