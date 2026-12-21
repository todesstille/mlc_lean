module

public import LeanLibrary.ComplexDynamics.SectorPullback.Exterior

/-! A coarse strip in the left half-plane is disjoint from the principal pullback. -/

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

def image (φ : ℂ → ℂ) (t : ℂ) := -4 / φ (param t)

theorem image_eq (φ : ℂ → ℂ) (t : ℂ) : image φ t = 1.14/normal φ t := by
  rw [image,normal,div_mul_eq_div_div]
  norm_num

theorem label_norm (ht : t ∈ disk) : ‖J t‖ ≤ 1.14/‖t‖ + 0.26 := by
  unfold J
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  rw [norm_mul,norm_mul,norm_inv,div_eq_mul_inv]
  norm_num;linarith [ht.2]

theorem change_bound (hφ : IsNormalizer φ) (ht : t ∈ disk)
    (hr : 0 < r) (hr' : r ≤ 1/5) (hh : ‖t‖ ≤ r) :
    ‖image φ t - J t - shift φ‖ ≤ 1.14 * (r/(1-r^2)^2) + 0.1*r := by
  have he : image φ t - J t - shift φ =
      1.14*(tail (normal φ) t - tail (normal φ) 0) - 0.1*t := by
    rw [image_eq,J,shift,tail_eq (normal_schlicht hφ) ht.1,div_eq_mul_inv];ring
  have ha := tail_variation (normal_schlicht hφ) hr (by nlinarith) hh
  have hb := ha.trans (div_le_div_of_nonneg_right hh (sq_nonneg _))
  rw [he]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul,norm_mul]; norm_num
  linarith

theorem shift_size (hφ : IsNormalizer φ) : ‖shift φ‖ ≤ 2.46 := by
  have he := norm_le_norm_sub_add (shift φ) 0.18
  norm_num at he;linarith [shift_bound hφ]

theorem large_change (hφ : IsNormalizer φ) (ht : t ∈ disk) (hz : 7 ≤ ‖J t‖) :
    ‖image φ t - J t‖ < 3 := by
  have hh : ‖t‖ ≤ 1/5 := by
    have hc : 6 ≤ 1.14/‖t‖ := by linarith [label_norm ht]
    rw [le_div_iff₀ (norm_pos_iff.mpr ht.1)] at hc
    linarith
  have he := change_bound hφ ht (by norm_num) (le_refl _) hh
  norm_num at he
  linarith [shift_size hφ,norm_le_norm_sub_add (image φ t - J t) (shift φ)]

theorem main_change (hφ : IsNormalizer φ) (ht : t ∈ disk) (hz : 9.89 ≤ ‖J t‖) :
    ‖image φ t - J t‖ < 2.64 := by
  have hh : ‖t‖ ≤ 1/8 := by
    have hc : 9.5 ≤ 1.14/‖t‖ := by linarith [label_norm ht]
    rw [le_div_iff₀ (norm_pos_iff.mpr ht.1)] at hc
    linarith
  have he := change_bound hφ ht (by norm_num) (by norm_num) hh
  norm_num at he
  linarith [shift_size hφ,norm_le_norm_sub_add (image φ t - J t) (shift φ)]

end LeanLibrary.SectorPullback
