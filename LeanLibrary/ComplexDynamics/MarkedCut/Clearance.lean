module

public import LeanLibrary.ComplexDynamics.CriticalInverse.Result

/-! Angular clearance of the reference petal from the critical cut. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCut

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.ExteriorStep
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f g j h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

variable {e : ℂ} {r : ℝ}

theorem projection_clearance (he : Direction e) (hz : z ∈ wing e) (hr : 4/27 ≤ r) :
    r * ‖z-27‖ ≤ 3 * ‖r*z-4‖ := by
  have hp := re_le_norm (((r:ℂ)*z-4) * conj e)
  rw [norm_mul,norm_conj,he.unit,mul_one,sub_mul,mul_assoc,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hp
  rw [show (4 * conj e).re = 4*e.re by norm_num] at hp
  change (27 * conj e).re ≤ (z * conj e).re at hz
  rw [show (27 * conj e).re = 27*e.re by norm_num] at hz
  have ht := mul_le_mul_of_nonneg_left hz (show 0 ≤ r by linarith)
  have hl := mul_le_mul_of_nonneg_left he.lo (show 0 ≤ 27*r-4 by linarith)
  have hu := norm_sub_le ((r:ℂ)*z-4) (↑(27*r-4):ℂ)
  rw [show (r:ℂ)*z-4-↑(27*r-4:ℝ) = r*(z-27) by push_cast;ring,
    norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ r),abs_of_nonneg (by linarith : 0 ≤ 27*r-4)] at hu
  linarith

theorem slit_clearance (hj : Inverse g j) (hw : w ∈ target) (hu : u ∉ cut) :
    ‖physical j w-criticalValue‖ ≤ 3 * ‖physical j w-u‖ := by
  rw [cut,mem_ofPred_eq,mem_slitPlane_iff] at hu
  push Not at hu
  obtain ⟨hl,hi⟩ := hu
  norm_num [criticalValue] at hl hi
  let r := -u.re
  have hr : 4/27 ≤ r := by unfold r;linarith
  have he : u = -(r:ℂ) := by apply Complex.ext <;> simp [r,hi]
  have hs : r * ‖j w-27‖ ≤ 3 * ‖r*j w-4‖ := by
    rcases hj.maps hw with h|h
    · exact projection_clearance upper_direction h hr
    · exact projection_clearance lower_direction h hr
  have hn := inverse_nonzero hj hw
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [mul_assoc 3,← norm_mul,← norm_mul,he,physical,criticalValue,
    show (-4/j w - -4/27)*j w = (4/27)*(j w-27) by field_simp;ring,
    show (-4/j w - -↑r)*j w = r*j w-4 by field_simp;ring,norm_mul,norm_div,norm_ofNat,norm_ofNat]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans hs

theorem critical_spacing (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    min (1/4) ‖w-1‖ ≤ 150 * ‖physical j w-criticalValue‖ := by
  have hh := (physical_chord hg hj hw LeanLibrary.AttractingSector.one_mem).1
  rw [physical_mark hg hj,normalize hg hj,norm_ofNat] at hh
  have hm : ‖j w‖ ≤ 27 * (2+‖w-1‖) := by
    have hu := norm_le_norm_sub_add w 1
    rw [norm_one] at hu
    linarith [(inverse_growth hg hj hw).2]
  rcases le_total ‖w-1‖ (1/4) with hw'|hw'
  · rw [min_eq_right hw']
    have hv : ‖j w‖ ≤ 81 := by linarith
    linarith [mul_le_mul_of_nonneg_left hv (norm_nonneg (physical j w-criticalValue)),
      norm_nonneg (physical j w-criticalValue)]
  · rw [min_eq_left hw']
    have hv : ‖j w‖ ≤ 27 * (9*‖w-1‖) := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < ‖w-1‖ by linarith)
    linarith [mul_le_mul_of_nonneg_left hv (norm_nonneg (physical j w-criticalValue))]

theorem cut_of_relative (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target)
    (hn : w ≠ 1) (hu : ‖u-physical j w‖ ≤ 1/4 * ‖physical j w-criticalValue‖) :
    u ∈ cut := by
  by_contra he
  have hl := slit_clearance hj hw he
  rw [norm_sub_rev (physical j w) u] at hl
  have hm := critical_spacing hg hj hw
  linarith [lt_min (by norm_num : (0:ℝ) < 1/4) (norm_sub_pos_iff.mpr hn)]

end LeanLibrary.MarkedCut
