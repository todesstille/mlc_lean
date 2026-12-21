module

public import LeanLibrary.ComplexDynamics.SectorPullback.Sector

/-! A sharp one-third disk for the entire principal inverse of the attracting sector. -/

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

theorem critical_cone (hz : 0 ≤ z.re) (hx : z.re ≤ 0.06) (hy : |z.im| ≤ 0.28)
    (hd : z.re < 2*z.im^2) :
    0.6 * |(ramified z).im| < -(ramified z).re := by
  have he : z.re^2 ≤ 0.06*z.re := by nlinarith
  have hs : |2*z.re + 3*z.re^2 - z.im^2| ≤ 4*z.im^2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg z.im,sq_nonneg z.re]
  have hi := mul_le_mul hy hs (abs_nonneg _) (by norm_num)
  rw [(CriticalInverse.parts z).1,(CriticalInverse.parts z).2,abs_mul]
  have hl := mul_le_mul_of_nonneg_left (show 1+z.re ≤ 1.06 by linarith) (sq_nonneg z.re)
  linarith [mul_nonneg hz (sq_nonneg z.im),show 0 < z.im^2 by linarith]

theorem cubic_disk (hy : sectorImage (model (z + sourcePoint))) (hz : 0 ≤ z.re) :
    ‖z + sourcePoint‖ ≤ 1/3 := by
  by_contra! h
  have hd := hy.marked
  rw [translate_model,add_sub_cancel_right] at hd
  have hm := hy.small.2
  rw [model,norm_mul,norm_pow] at hm
  have hs : ‖1+(z+sourcePoint)‖^2 ≤ 0.516 := by
    linarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖1+(z+sourcePoint)‖)]
  have he := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
  rw [norm2] at he hs
  norm_num [sourcePoint] at he hs
  have hx : z.re ≤ 0.06 := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have hi : |z.im| ≤ 0.28 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.28),sq_abs]
    nlinarith [sq_nonneg z.re]
  exact hd.not_gt (critical_cone hz hx hi (by nlinarith))

theorem main_disk (hy : sectorImage y) : ‖cubic y‖ ≤ 1/3 := by
  by_cases hn : y = criticalValue
  · rw [hn,cubic_value];norm_num [sourcePoint]
  have hw := (hy.window hn).1
  apply cubic_disk
  · rwa [← cubic,cubic_right hw]
  · exact (root_solves hw).1.1.le

end LeanLibrary.SectorPullback
