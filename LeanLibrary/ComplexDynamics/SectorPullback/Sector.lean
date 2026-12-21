module

public import LeanLibrary.ComplexDynamics.RepellingFatou.Result

/-! The attracting sector as an elementary constraint on physical critical values. -/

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

theorem right_sector (hz : z ∈ sector) : 27 ≤ z.re + 0.6*|z.im| := by
  have hh : 0 ≤ (z-27).re * ExteriorStep.upper.re + |(z-27).im| / 2 := by
    rcases hz with h|h
    · linarith [upper_iff.mp h,le_abs_self (z-27).im]
    · linarith [lower_iff.mp h,neg_le_abs (z-27).im]
  rw [sub_re,sub_im,re_ofNat,im_ofNat,sub_zero] at hh
  have hs := upper_direction.lo
  by_contra! h
  linarith [mul_nonneg (sub_nonneg.mpr (by linarith [abs_nonneg z.im] : z.re ≤ 27))
    (sub_nonneg.mpr hs),abs_nonneg z.im]

def sectorImage (y : ℂ) : Prop := -4/y ∈ sector

theorem sectorImage.small (hy : sectorImage y) : y ≠ 0 ∧ ‖y‖ < 0.172 := by
  have he := sector_norm hy
  have hn : y ≠ 0 := by intro hh;norm_num [hh] at he
  rw [norm_div,norm_neg,norm_ofNat,le_div_iff₀ (norm_pos_iff.mpr hn)] at he
  exact ⟨hn,by linarith⟩

theorem sectorImage.direction (hy : sectorImage y) :
    y.re + 27/4 * ‖y‖^2 ≤ 0.6 * |y.im| := by
  have he := right_sector hy
  have hn := Complex.normSq_pos.mpr hy.small.1
  rw [div_re,div_im,neg_re,neg_im,re_ofNat,im_ofNat,neg_zero,zero_mul,zero_div,
    add_zero,zero_mul,zero_div,zero_sub,abs_neg,abs_div,abs_mul,abs_neg,
    abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 4),← mul_div_assoc,← add_div,
    le_div_iff₀ hn] at he
  rw [Complex.sq_norm]
  linarith

theorem sectorImage.marked (hy : sectorImage y) :
    -(y-criticalValue).re ≤ 0.6 * |(y-criticalValue).im| := by
  have hs := hy.direction
  rw [norm2] at hs
  norm_num [criticalValue]
  linarith [sq_nonneg (y.re+4/27),sq_nonneg y.im]

theorem sectorImage.window (hy : sectorImage y) (hn : y ≠ criticalValue) :
    y ∈ CriticalInverse.window := by
  refine ⟨?_,mem_ball_zero_iff.mpr (by linarith [hy.small.2])⟩
  rw [cut,mem_ofPred_eq,mem_slitPlane_iff]
  by_cases hh : (y-criticalValue).im = 0
  · have he := hy.marked
    rw [hh,abs_zero] at he
    exact Or.inl (lt_of_le_of_ne (by linarith) fun h =>
      sub_ne_zero.mpr hn (Complex.ext h.symm hh))
  exact Or.inr hh

end LeanLibrary.SectorPullback
