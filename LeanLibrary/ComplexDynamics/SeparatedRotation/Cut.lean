module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Criteria

/-! Both inverse sheets over the safe region avoid the real cut. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeparatedRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem left_ratio (hz : 1 < ‖z‖) :
    ‖Q z‖ ≤ (‖z‖ + 1/‖z‖) * (‖z+1‖/‖z-1‖)^5 := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have he : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h;rw [h,norm_one] at hz;linarith)
  have hh : Q z = (z-1/z)*((z+1)/(z-1))^5 := by
    rw [Q]
    field_simp
    ring
  rw [hh,norm_mul,norm_pow,norm_div]
  have hs := norm_sub_le z (1/z)
  rw [norm_div,norm_one] at hs
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem left_large (hz : 1 < ‖z‖) (h : safe (Q z)) (hr : z.re ≤ 0) : 7 < ‖z‖ := by
  by_contra! hh
  have hs : ‖z+1‖ ≤ ‖z-1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm2_add,norm2_sub];linarith
  have hp := div_le_one_of_le₀ hs (norm_nonneg _)
  have he := (left_ratio hz).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) hp))
  have hl : ‖z‖ + 1/‖z‖ ≤ 7.2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < ‖z‖)]
    nlinarith
  exact h.1.not_ge (he.trans hl)

theorem left_larger (hz : 1 < ‖z‖) (h : safe (Q z)) (hr : z.re ≤ 0)
    (hi : |z.im| ≤ 3) : 12 < ‖z‖ := by
  have hm := left_large hz h hr
  by_contra! hh
  have hx : z.re ≤ -0.9*‖z‖ := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hc
    nlinarith [norm2 z,mul_nonpos_of_nonpos_of_nonneg hr (norm_nonneg z)]
  have he : z-1 ≠ 0 := sub_ne_zero.mpr (by intro hl;rw [hl,norm_one] at hz;linarith)
  have hs : ‖z+1‖/‖z-1‖ ≤ 0.9 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr he),
      ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 0.9*‖z-1‖),
      mul_pow,norm2_add,norm2_sub]
    nlinarith
  have hb : ‖z‖ + 1/‖z‖ ≤ 12.15 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < ‖z‖)]
    nlinarith
  have ht := (left_ratio hz).trans (mul_le_mul hb (pow_le_pow_left₀ (by positivity) hs 5)
    (by positivity) (by norm_num))
  linarith [h.1]

theorem left_off (hz : 1 < ‖z‖) (h : safe (Q z)) (hr : z.re ≤ 0) : 3 < |z.im| := by
  by_contra! hi
  have hn := left_larger hz h hr hi
  have hx : z.re ≤ -11 := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hc
    nlinarith [norm2 z]
  have he := (outer_model (by linarith : 9.91 ≤ ‖z‖)).2
  have hp := (pole_bounds (by linarith : z.re ≤ 3) (by linarith)).1
  have hq := (pole_bounds (by linarith : z.re ≤ 3) (by linarith)).2
  have ha := (Complex.re_le_norm _).trans he
  have hb := abs_le.mp ((abs_im_le_norm _).trans he)
  rw [sub_re,sub_re,sub_re,re_ofNat] at ha
  simp only [sub_im,im_ofNat] at hb
  rcases h.2 with h|h
  · linarith
  have hl := abs_le.mp (hq.trans hi)
  have hc : |(Q z).im| ≤ 8 := by rw [abs_le];constructor <;> linarith
  exact h.not_ge hc

theorem safe_image (hφ : IsNormalizer φ) (ht : t ∈ disk) (hs : separated (J t))
    (h : safe (Q (J t))) : SectorPullback.image φ t ∈ slitPlane := by
  rcases le_total (-0.18) (J t).re with hz|hz
  · exact image_slit hφ ht hz hs
  have hr : (J t).re ≤ 0 := by linarith
  have hd := large_change hφ ht (left_large hs.1 h hr).le
  have hh := abs_im_le_norm (SectorPullback.image φ t - J t)
  rw [sub_im] at hh
  rw [mem_slitPlane_iff]
  right
  intro hi
  rw [hi,zero_sub,abs_neg] at hh
  linarith [left_off hs.1 h hr]

theorem safe_pre (hφ : IsNormalizer φ) (hu : u ∈ X) (hh : safe (project u)) :
    project (step φ u) ∈ slitPlane := by
  have ht := label_spec hu
  have hs : separated (J (label u)) := by
    rw [ht.2];exact ⟨outside (on_base hu),disks (on_base hu)⟩
  have hp : safe (Q (J (label u))) := by
    rw [ht.2,exterior_equation (on_base hu)];exact hh
  rw [projection _ hu,← SectorPullback.image_eq]
  exact safe_image hφ ht.1 hs hp

end LeanLibrary.SeparatedRotation
