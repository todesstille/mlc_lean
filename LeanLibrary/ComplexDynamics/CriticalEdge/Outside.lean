module

public import LeanLibrary.ComplexDynamics.CriticalEdge.Window

/-! The entire vertical seam and both tails choose the primary sheet according to height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalEdge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

def outer (w : ℂ) := w ∈ target ∧ 2*(w.re-1) < |w.im|

theorem seam_outer (hw : w.re = 1) (hi : w.im ≠ 0) : outer w := by
  refine ⟨le_of_eq hw.symm,?_⟩
  rw [hw,sub_self,mul_zero]
  exact abs_pos.mpr hi

theorem outer.nonzero (hw : outer w) : w ≠ 1 := by
  intro he;have hh := hw.2;simp [he] at hh

theorem outer.high (hw : w ∈ target) (hr : w.re ≤ 2) (hi : 2 < |w.im|) : outer w :=
  ⟨hw,by linarith⟩

theorem strong_clear (hz : 0.58*(z-27).re < |(z-27).im|) : clear 27 z := by
  rw [sub_re,sub_im,re_ofNat,im_ofNat,sub_zero] at hz
  have hs : 1.73 ≤ Real.sqrt 3 := by norm_num [Real.le_sqrt]
  unfold clear
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.im),abs_nonneg z.im]

variable (d : Charts f S A j g G H)

include d in
theorem outside (hw : outer w) : clear 27 (j w) ∧ 0 < (j w).im*w.im := by
  have hx : 0.58*(j w - 27).re < |(j w - 27).im| := by
    by_contra! h
    have hh := central_image d.tilted h
    rw [d.chart.right hw.1] at hh
    exact hw.2.not_ge hh
  have he := end_sign d.tilted (d.chart.maps hw.1) hx
  rw [d.chart.right hw.1,sub_im,im_ofNat,sub_zero] at he
  refine ⟨strong_clear hx,?_⟩
  rcases he with ⟨h,h'⟩|⟨h,h'⟩
  · exact mul_pos h h'
  · exact mul_pos_of_neg_of_neg h h'

include d in
theorem lift_sign (hw : outer w) (hs : Sign s) (h : 0 < s.re*w.im) :
    0 < (SheetVertex.side j id s w).re := by
  let v := CriticalPair.up (physical j w)
  have he : project v = j w := (up_project _).trans (unproject j w)
  have hn : v ≠ 0 := by
    intro ht
    have hh := (d.toData.image hw.1).small.1
    apply hh; rw [← up_sq (physical j w),show CriticalPair.up (physical j w) = 0 from ht];norm_num
  have hp : 0 < v.im := by
    apply up_pos
    have hh := safe_slit (safe_sector (d.toData.image hw.1))
    rw [mem_slitPlane_iff,neg_re,neg_im]
    by_cases h' : (physical j w).im = 0
    · left; by_contra! hc
      exact real_misses (by linarith : 0 ≤ (physical j w).re) h' hh
    exact Or.inr (neg_ne_zero.mpr h')
  have hi := (outside d hw).2
  rw [← he,project,div_im] at hi
  norm_num [mul_im,sq] at hi
  have ht : 0 < v.re * w.im := by
    have hb := mul_neg_of_neg_of_pos hi (mul_pos (normSq_pos.mpr hn) (normSq_pos.mpr hn))
    rw [mul_right_comm,div_mul_cancel₀ _ (mul_pos (normSq_pos.mpr hn) (normSq_pos.mpr hn)).ne'] at hb
    apply pos_of_mul_pos_right _ hp.le
    linarith
  unfold SheetVertex.side SheetVertex.line
  rcases hs with rfl|rfl
  · rw [one_re,one_mul] at h
    rw [one_mul];exact pos_of_mul_pos_left ht h.le
  · rw [neg_re,one_re,neg_one_mul] at h
    rw [neg_one_mul,neg_re]
    apply pos_of_mul_pos_left _ h.le
    rw [neg_mul_neg];exact ht

end LeanLibrary.CriticalEdge
