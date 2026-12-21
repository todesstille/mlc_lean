module

public import LeanLibrary.ComplexDynamics.SectorPullback.Result

/-! Odd-part area bound and a real-part criterion in the ellipse parameter. -/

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

theorem odd_obstruction (hf : IsSchlicht f) (hn : w ≠ 0) (hh : (f w)^2 ∉ slitPlane) :
    (w^2).re + ‖w^2‖ ≤ 2*‖w^2‖^2 * ‖tail f w‖^2 := by
  have he : (f w).re = 0 := by
    by_contra hp
    apply hh
    rw [mem_slitPlane_iff,sq,mul_re,mul_im]
    by_cases hi : (f w).im = 0
    · left;rw [hi,zero_mul,sub_zero];exact mul_self_pos.mpr hp
    right
    rw [mul_comm (f w).im,← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hp hi)
  have hr := abs_re_le_norm (tail f w)
  rw [tail_eq hf hn,sub_re,inv_re,he,zero_div,zero_sub,abs_neg,inv_re,abs_div,
    normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg ‖w‖),div_le_iff₀
      (sq_pos_of_pos (norm_pos_iff.mpr hn))] at hr
  have hk := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs,mul_pow] at hk
  rw [norm_pow,sq w,mul_re,tail_eq hf hn]
  linarith [norm2 w]

theorem obstruction (hf : IsSchlicht f) (ht : t ∈ disk) (hh : f t ∉ slitPlane) :
    ∃ g w, IsSchlicht g ∧ w ≠ (0:ℂ) ∧ g (-w) = -g w ∧
      ‖w‖^2 = ‖t‖ ∧ t.re + ‖t‖ ≤ 2*‖t‖^2*‖tail g w‖^2 := by
  let w := Complex.sqrt t
  have he : w^2 = t := Complex.sq_sqrt t
  have hn : w ≠ 0 := by intro h;rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at he;exact ht.1 he.symm
  have hm : ‖w‖^2 = ‖t‖ := by rw [← norm_pow,he]
  have hw : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by nlinarith [disk_small ht])
  obtain ⟨g,hg,ho,hq,_⟩ := Complex.exists_odd_isSchlicht_sq_eq hf
  refine ⟨g,w,hg,hn,ho w hw,hm,?_⟩
  have hs : (g w)^2 ∉ slitPlane := by rw [hq w hw,he];exact hh
  simpa only [he] using odd_obstruction hg hn hs

end LeanLibrary.SeparatedRotation
