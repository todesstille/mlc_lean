module

public import LeanLibrary.ComplexDynamics.AttractingSector.Wings

/-! Chord estimates on one wing and on opposite sides of the sector. -/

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

theorem wing_length (hg : Tilted f g) (he : Direction e)
    (hz : z ∈ wing e) (hw : w ∈ wing e) :
    0.045 * ‖z-w‖ ≤ ‖g z - g w‖ ∧ ‖g z - g w‖ ≤ 0.22 * ‖z-w‖ := by
  have ha := wing_coord hg he
  constructor
  · by_cases hn : z = w
    · simp [hn]
    obtain ⟨x,hx,heq⟩ := projected_mean (wing_convex e) ha hw hz hn 1
    rw [mul_one,mul_one] at heq
    have hh := hg.real he (wing_deep he hx)
    rw [heq] at hh
    have h := hh.trans (re_le_norm _)
    rwa [norm_div,le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))] at h
  · exact (wing_convex e).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (ha z hz).differentiableAt)
      (fun _ hz => (hg.size he (wing_deep he hz)).2.1) hw hz

theorem wing_mean (hg : Tilted f g) (he : Direction e)
    (hz : z ∈ wing e) (hw : w ∈ wing e) (q : ℂ) :
    ∃ x ∈ deep e, (deriv g x * ((z - w) * q)).re = ((g z - g w) * q).re := by
  by_cases hn : z = w
  · exact ⟨z,wing_deep he hz,by simp [hn]⟩
  obtain ⟨x,hx,heq⟩ := projected_mean (wing_convex e) (wing_coord hg he)
    hw hz hn ((z-w) * q)
  rw [← mul_assoc ((g z-g w)/(z-w)),div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at heq
  exact ⟨x,wing_deep he hx,heq⟩

theorem wing_im (hg : Tilted f g) (he : Direction e) (hz : z ∈ wing e) :
    ∃ x ∈ deep e, (deriv g x * (z-27)).im = (g z).im := by
  obtain ⟨x,hx,heq⟩ := wing_mean hg he hz (vertex e) I
  rw [← mul_assoc,mul_I_re,mul_I_re,hg.marked,sub_im,one_im,sub_zero,neg_inj] at heq
  exact ⟨x,hx,heq⟩

theorem cross_im {v : ℂ} {a : ℝ} (ha : 0 < a) (hv : |v.re| ≤ 0.58*a)
    (hu : 0.045 ≤ u.re) (hs : |u.im| ≤ 0.72*u.re) :
    0.026 * a ≤ u.re*a + u.im*v.re := by
  have hh : |u.im*v.re| ≤ 0.72 * u.re * (0.58*a) := by
    rw [abs_mul]
    gcongr
  linarith [(abs_le.mp hh).1,mul_le_mul_of_nonneg_right hu ha.le]

theorem cross_length (hg : Tilted f g)
    (hz : z ∈ wing upper) (hw : w ∈ wing (conj upper))
    (hz' : z ∉ wing (conj upper)) (hw' : w ∉ wing upper) :
    0.022 * ‖z-w‖ ≤ ‖g z - g w‖ ∧ ‖g z - g w‖ ≤ 0.26 * ‖z-w‖ := by
  obtain ⟨hp,hq⟩ := left_upper hz hz'
  obtain ⟨hr,hs⟩ := left_lower hw hw'
  have hu := norm_vertical hp hq (abs_of_pos hp)
  have hl := norm_vertical hr hs (abs_of_neg (neg_pos.mp hr))
  obtain ⟨x,hx,hx'⟩ := wing_im hg upper_direction hz
  obtain ⟨y,hy,hy'⟩ := wing_im hg lower_direction hw
  have hm := cross_im hp hq (hg.real upper_direction hx) (hg.slope upper_direction hx)
  have hf : 0.026 * (-(w-27).im) ≤ -(deriv g y * (w-27)).im := by
    have hg' := cross_im (v := -(w-27)) hr (by simpa only [neg_re,abs_neg] using hs)
      (hg.real lower_direction hy) (hg.slope lower_direction hy)
    rw [neg_re] at hg'
    rw [mul_im]
    linarith
  rw [← mul_im, hx'] at hm
  rw [hy'] at hf
  have ht := im_le_norm (g z - g w)
  rw [sub_im] at ht
  have hd := norm_sub_le (z-27) (w-27)
  rw [sub_sub_sub_cancel_right] at hd
  have hh := im_le_norm (z-w)
  have h₁ := (wing_length hg upper_direction hz (vertex upper)).2
  have h₂ := (wing_length hg lower_direction hw (vertex (conj upper))).2
  have h₃ := norm_sub_le (g z - g 27) (g w - g 27)
  rw [sub_sub_sub_cancel_right] at h₃
  rw [sub_im] at hh
  simp only [sub_im] at hp hr hu hl hm hf
  constructor <;> linarith

theorem sector_length (hg : Tilted f g) (hz : z ∈ sector) (hw : w ∈ sector) :
    0.022 * ‖z-w‖ ≤ ‖g z - g w‖ ∧ ‖g z - g w‖ ≤ 0.26 * ‖z-w‖ := by
  have same {e} (he : Direction e) (h : z ∈ wing e) (k : w ∈ wing e) :
      0.022 * ‖z-w‖ ≤ ‖g z - g w‖ ∧ ‖g z - g w‖ ≤ 0.26 * ‖z-w‖ := by
    obtain ⟨hl,hu⟩ := wing_length hg he h k
    constructor <;> linarith [norm_nonneg (z-w)]
  by_cases hu : z ∈ wing upper ∧ w ∈ wing upper
  · exact same upper_direction hu.1 hu.2
  by_cases hl : z ∈ wing (conj upper) ∧ w ∈ wing (conj upper)
  · exact same lower_direction hl.1 hl.2
  rcases hz with h|h
  · have hn := fun k => hu ⟨h,k⟩
    have hk := hw.resolve_left hn
    exact cross_length hg h hk (fun y => hl ⟨y,hk⟩) hn
  · have hn := fun k => hl ⟨h,k⟩
    have hk := hw.resolve_right hn
    rw [norm_sub_rev,norm_sub_rev (g z)]
    exact cross_length hg hk h hn (fun y => hu ⟨y,hk⟩)

end LeanLibrary.AttractingSector
