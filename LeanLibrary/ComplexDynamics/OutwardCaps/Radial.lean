module

public import LeanLibrary.ComplexDynamics.OutwardCaps.Defs

public section

namespace LeanLibrary.OutwardCaps

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation

theorem cap_radial_order {u v : ℂ} {b r s : ℝ} (hc : OuterCap v b)
    (hu : ‖u‖ = 1) (hr : 0 < r) (hs : r < s) (ht : s ≤ 1)
    (hw : (r:ℂ)*u ∈ closedBall v b) : (s:ℂ)*u ∈ ball v b := by
  -- BEGIN PROOF
  have hs₀ : 0 < s := hr.trans hs
  have hrs : r * s ≤ 1 := by
    calc
      r * s ≤ 1 * s := mul_le_mul_of_nonneg_right (hs.le.trans ht) hs₀.le
      _ ≤ 1 := by simpa using ht
  have hunit : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hid :
      r * (dist ((s : ℂ) * u) v ^ 2 - b ^ 2) -
        s * (dist ((r : ℂ) * u) v ^ 2 - b ^ 2) =
      (s - r) * (r * s - (‖v‖ ^ 2 - b ^ 2)) := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination ((s - r) * r * s) * hunit
  have hneg : r * s - (‖v‖ ^ 2 - b ^ 2) < 0 := by
    linarith [hc.strict]
  have hlt : r * (dist ((s : ℂ) * u) v ^ 2 - b ^ 2) -
      s * (dist ((r : ℂ) * u) v ^ 2 - b ^ 2) < 0 := by
    rw [hid]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) hneg
  have hwr := (sq_le_sq₀ dist_nonneg hc.positive.le).mpr (mem_closedBall.mp hw)
  have hterm : s * (dist ((r : ℂ) * u) v ^ 2 - b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs₀.le (sub_nonpos.mpr hwr)
  apply mem_ball.mpr
  apply (sq_lt_sq₀ dist_nonneg hc.positive.le).mp
  by_contra! h
  have hsr := mul_nonneg hr.le (sub_nonneg.mpr h)
  linarith
  -- END PROOF

end LeanLibrary.OutwardCaps
