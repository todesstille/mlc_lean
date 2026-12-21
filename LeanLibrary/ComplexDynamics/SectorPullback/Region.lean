module

public import LeanLibrary.ComplexDynamics.SectorPullback.Shift

/-! Uniform exclusion of a horizontal half-strip for the principal inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorPullback

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

/-- This region suffices to keep the second preimages off the negative ray. -/
def safe (z : ℂ) : Prop := 7.2 < ‖z‖ ∧ (0 < z.re ∨ 8 < |z.im|)

theorem safe_sector (hz : z ∈ sector) : safe z := by
  refine ⟨by linarith [sector_norm hz],?_⟩
  by_contra! h
  linarith [right_sector hz]

theorem pole_bounds (hz : z.re ≤ 3) (hn : 9.89 ≤ ‖z‖) :
    (49 / (z-3.25)).re ≤ 0 ∧ |z.im + (49/(z-3.25)).im| ≤ |z.im| := by
  have hh : 6 ≤ ‖z-3.25‖ := by
    have hc := norm_sub_norm_le z (3.25:ℂ)
    norm_num at hc;linarith
  have hs : 36 ≤ normSq (z-3.25) := by
    rw [normSq_eq_norm_sq];nlinarith
  have hp : 0 < normSq (z-3.25) := by linarith
  constructor
  · rw [div_re,re_ofNat,im_ofNat,zero_mul,zero_div,add_zero,sub_re]
    apply div_nonpos_of_nonpos_of_nonneg _ hp.le
    norm_num;linarith
  · rw [div_im,re_ofNat,im_ofNat,zero_mul,zero_div,zero_sub,sub_im]
    rw [show (3.25:ℂ).im = 0 by norm_num,sub_zero,
      show z.im + -(49*z.im / normSq (z-3.25)) =
        z.im * (1-49/normSq (z-3.25)) by ring,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor
    · linarith [(div_le_iff₀ hp).mpr (show 49 ≤ 2*normSq (z-3.25) by linarith)]
    · linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 49) hp.le]

theorem sector_source (hz : Q z ∈ sector) (hn : 9.89 ≤ ‖z‖) :
    3 < z.re ∨ 11 < |z.im| := by
  by_contra! h
  have he : ‖Q z - z - 10 - 49 / (z - 3.25)‖ ≤ 0.4 := by
    apply le_trans (value_error (by linarith : 3.25 < ‖z‖) (by norm_num : (3.25:ℝ)*0.102 < 1) ?_)
    · norm_num
    · rw [norm_inv,← one_div,div_le_iff₀ (by linarith : 0 < ‖z‖)]; linarith
  obtain ⟨hp,hq⟩ := pole_bounds h.1 hn
  have hr := (Complex.re_le_norm _).trans he
  have hi := abs_le.mp ((abs_im_le_norm _).trans he)
  rw [sub_re,sub_re,sub_re,re_ofNat] at hr
  simp only [sub_im,im_ofNat] at hi
  have hk : |(Q z).im| ≤ 11.4 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hq]
  linarith [right_sector hz]

theorem image_safe (hφ : IsNormalizer φ) (ht : t ∈ disk)
    (hz : Q (J t) ∈ sector) (hn : 9.89 ≤ ‖J t‖) : safe (image φ t) := by
  have hh := main_change hφ ht hn
  refine ⟨?_,?_⟩
  · have he := norm_sub_norm_le (J t) (image φ t)
    rw [norm_sub_rev] at he;linarith
  rcases sector_source hz hn with hr|hi
  · have he := (abs_le.mp (abs_re_le_norm (image φ t - J t))).1
    rw [sub_re] at he
    left;linarith
  · have he := abs_im_le_norm (image φ t - J t)
    rw [sub_im,abs_sub_comm] at he
    right;linarith [abs_sub_abs_le_abs_sub (J t).im (image φ t).im]

end LeanLibrary.SectorPullback
