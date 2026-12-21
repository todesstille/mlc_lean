module

public import LeanLibrary.ComplexDynamics.RotatedPolygon.Result

/-! Uniform first Laurent correction for all normalized base maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InfinityJet

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

/-- Analytic continuation of the displacement of the reciprocal coordinate. -/
def disp (f : ℂ → ℂ) (z : ℂ) :=
  dslope (slopeMap f) 0 z / (coeff f * slopeMap f z)

def drift (f : ℂ → ℂ) := dslope (disp f) 0

def slopeTerm (f : ℂ → ℂ) := -(drift f 0) / coeff f

theorem disp_zero (h : f ∈ baseClass) : disp f 0 = 1 := by
  rw [disp,dslope_same,(slope_analytic (base_data h)).2,mul_one]
  exact div_self (coeff_ne h)

theorem disp_value (h : f ∈ baseClass) (hz : ‖z‖ ≤ radius) (hn : z ≠ 0) :
    disp f z = transit f (f z) - transit f z := by
  have he : slopeMap f z ≠ 0 := norm_pos_iff.mp (by linarith [(slope_close h hz).2])
  have := coeff_ne h
  rw [disp,dslope_of_ne _ hn,slope_def_field,(slope_analytic (base_data h)).2,
    sub_zero,← slope_product (base_data h) z]
  unfold transit invertAt
  field_simp
  ring

theorem drift_regular (h : f ∈ baseClass) :
    AnalyticOnNhd ℂ (drift f) (ball 0 radius) := by
  have hh := (slope_analytic (base_data h)).1.mono
    (ball_subset_ball (show radius ≤ 1/2 by norm_num [radius]))
  refine AnalyticOnNhd.dslope (f := disp f) ?_ _
  intro z hz
  have he : slopeMap f z ≠ 0 :=
    norm_pos_iff.mp (by linarith [(slope_close h (mem_ball_zero_iff.mp hz).le).2])
  exact ((hh z hz).dslope 0).div (analyticAt_const.mul (hh z hz))
    (mul_ne_zero (coeff_ne h) he)

theorem drift_eq (h : f ∈ baseClass) (hz : ‖z‖ ≤ radius) (hn : z ≠ 0) :
    z * drift f z = transit f (f z) - transit f z - 1 := by
  simpa [drift,smul_eq_mul,disp_zero h,disp_value h hz hn] using sub_smul_dslope (disp f) 0 z

end LeanLibrary.InfinityJet
