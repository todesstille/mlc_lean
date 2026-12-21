module

public import LeanLibrary.ComplexDynamics.SheetSign.Shrink

/-! No crossing of the cut during radial deformation of the disk map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetSign

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem left_slit (hf : IsSchlicht f) (ht : t ∈ disk) (hz : 7 < ‖J t‖)
    (hi : 3 < |(J t).im|) : f t ∈ slitPlane := by
  have hh : ‖t‖ ≤ 1/5 := by
    have hc : 6 ≤ 1.14/‖t‖ := by linarith [label_norm ht]
    rw [le_div_iff₀ (norm_pos_iff.mpr ht.1)] at hc
    linarith
  have ha := tail_variation hf (by norm_num : (0:ℝ) < 1/5) (by norm_num) hh
  norm_num at ha
  have hb : ‖tail f t‖ ≤ 9/4 := by
    linarith [tail_at_origin hf,norm_le_norm_sub_add (tail f t) (tail f 0)]
  have he : ‖1.14/f t - J t‖ < 3 := by
    rw [show 1.14/f t - J t = 1.14*tail f t - 0.1*t + 0.18 by
      rw [J,tail_eq hf ht.1,div_eq_mul_inv];ring]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left (norm_sub_le _ _) _) ?_
    rw [norm_mul,norm_mul];norm_num;linarith
  have hc := (abs_im_le_norm _).trans_lt he
  rw [mem_slitPlane_iff]
  right
  intro hi'
  have hn : (1.14/f t).im = 0 := by rw [div_im,hi'];norm_num
  rw [sub_im,hn,zero_sub,abs_neg] at hc;linarith

theorem slit_during (hf : IsSchlicht f) (ht : t ∈ disk) (hs : separated (J t))
    (hh : safe (Q (J t))) : f t ∈ slitPlane := by
  rcases le_total (-0.18) (J t).re with hz|hz
  · exact separated_slit hf ht hz hs
  have hr : (J t).re ≤ 0 := by linarith
  exact left_slit hf ht (left_large hs.1 hh hr) (left_off hs.1 hh hr)

def path (f : ℂ → ℂ) (t : ℂ) (r : ℝ) :=
  Complex.sqrt (-t)*Complex.sqrt (shrink f r t/t)

theorem path_continuous (hf : IsSchlicht f) (ht : t ∈ disk) :
    ContinuousOn (path f t) (Icc (0:ℝ) 1) := by
  have hs := differentiableOn_sqrt.continuousOn
  have hc := (shrink_continuous hf ht).div_const t
  exact continuousOn_const.mul (hs.comp hc
    (fun _ hr => rotation_inv (shrink_schlicht hf hr) ht.1 ht.2.le))

theorem path_nonzero (hf : IsSchlicht f) (ht : t ∈ disk) (hs : separated (J t))
    (hh : safe (Q (J t))) (hr : r ∈ Icc (0:ℝ) 1) : (path f t r).im ≠ 0 := by
  have he : shrink f r t = -(path f t r)^2 := by
    rw [path,mul_pow,Complex.sq_sqrt,Complex.sq_sqrt,neg_mul,neg_neg,mul_div_cancel₀ _ ht.1]
  have hc := slit_during (shrink_schlicht hf hr) ht hs hh
  rw [he,mem_slitPlane_iff,neg_re,neg_im,sq,mul_re,mul_im] at hc
  intro hn
  simp only [hn,mul_zero,zero_mul,sub_zero,add_zero,neg_zero,ne_eq,not_true_eq_false,or_false] at hc
  nlinarith

theorem preserve (hf : IsSchlicht f) (ht : t ∈ disk) (hs : separated (J t))
    (hh : safe (Q (J t))) :
    0 < (Complex.sqrt (-t)*Complex.sqrt (f t/t)).im * (Complex.sqrt (-t)).im := by
  let c (r : ℝ) := (path f t r).im * (path f t 0).im
  have hc : ContinuousOn c (Icc (0:ℝ) 1) :=
    (continuous_im.comp_continuousOn (path_continuous hf ht)).mul continuousOn_const
  have hl : (0:ℝ) ∈ Icc 0 1 := by simp
  have hr : (1:ℝ) ∈ Icc 0 1 := by simp
  have hn := path_nonzero hf ht hs hh hl
  have hp : 0 < c 0 := mul_self_pos.mpr hn
  have he : 0 < c 1 := by
    by_contra! h
    obtain ⟨r,hr',he'⟩ := isPreconnected_Icc.intermediate_value hr hl hc
      (show (0:ℝ) ∈ Icc (c 1) (c 0) from ⟨h,hp.le⟩)
    exact mul_ne_zero (path_nonzero hf ht hs hh hr') hn he'
  simpa only [c,path,shrink_zero hf,shrink_one hf,div_self ht.1,Complex.sqrt_one,mul_one] using he

end LeanLibrary.SheetSign
