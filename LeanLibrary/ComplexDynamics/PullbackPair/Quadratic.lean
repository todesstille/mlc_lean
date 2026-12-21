module

public import LeanLibrary.ComplexDynamics.PullbackPair.Branches

/-! Any quadratic inverse over an admissible point satisfies the same bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PullbackPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem quadratic_pulled (hy : allowed (Qzero x)) : Pulled Qzero univ (Qzero x) x := by
  have hn : x ≠ 0 := by
    intro he;have hh := hy.ne;simp [he,Qzero] at hh
  have hs : -4/x ∈ slitPlane := by
    have hh := hy.slit
    rw [mem_slitPlane_iff]
    by_cases hi : x.im = 0
    · have hp : x.re < 0 := by
        by_contra! h
        rw [mem_slitPlane_iff,Qzero] at hh
        norm_num [sq,mul_re,mul_im,hi] at hh
        nlinarith
      left
      rw [div_re,neg_re,neg_im,re_ofNat,im_ofNat,neg_zero,zero_mul,zero_div,add_zero]
      exact div_pos (by linarith) (normSq_pos.mpr hn)
    · right
      rw [div_im,neg_re,neg_im,re_ofNat,im_ofNat,neg_zero,zero_mul,zero_div,zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hi) (normSq_pos.mpr hn).ne')
  refine ⟨mem_univ _,rfl,hs,?_,?_⟩
  · have hl := hy.1.1
    rw [norm_div,norm_neg,norm_ofNat,lt_div_iff₀ (norm_pos_iff.mpr hy.ne)] at hl
    have hh := norm_sub_norm_le ((27/16:ℂ)*x^2) (-x)
    rw [sub_neg_eq_add,add_comm,← Qzero,norm_mul,norm_neg,norm_pow] at hh
    norm_num at hh
    rw [norm_div,norm_neg,norm_ofNat,lt_div_iff₀ (norm_pos_iff.mpr hn)]
    by_contra! h
    nlinarith
  · intro hb
    let z := -4/x
    change 34 ≤ ‖z‖ at hb
    have he : F Qzero z = -4/Qzero x := by
      rw [F,show z = _ from rfl,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0)]
    rw [← he,quad_eq (by linarith : 6.75 < ‖z‖),quad]
    change ‖z + 6.75 + 45.5625 / (z - 6.75) - z - 10‖ ≤ 5
    rw [show z + 6.75 + 45.5625 / (z - 6.75) - z - 10 =
        45.5625 / (z - 6.75) - 3.25 by ring]
    have hd : 27 ≤ ‖z-6.75‖ := by
      have hh := norm_sub_norm_le z (6.75:ℂ)
      norm_num at hh;linarith
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_div];norm_num
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 45.5625)
      (by norm_num : (0:ℝ) < 27) hd]

end LeanLibrary.PullbackPair
