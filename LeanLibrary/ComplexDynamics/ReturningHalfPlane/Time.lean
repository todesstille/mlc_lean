module

public import LeanLibrary.ComplexDynamics.SecondPhaseCut.Result

/-! A common terminal half-plane for a full turn throughout the phase disc. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturningHalfPlane

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.RepellingFatou
open LeanLibrary.FlightSelection LeanLibrary.MovingFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.InouShishikuraDomain LeanLibrary.RootPetal
variable {e u : ℂ} {n N : ℕ} {ρ : ℝ} {Y G : ℂ → ℂ → ℂ} {X : ℂ → ℂ}

theorem left_time {b : ℂ} (hd : 1 ≤ D)
    (hb : ‖b-1‖ ≤ 1/8192) (hy : ‖b*y+D‖ ≤ D/3) : ‖y+D‖ ≤ D/2 := by
  have hn := norm_le_norm_sub_add (1:ℂ) b
  rw [norm_one,norm_sub_rev] at hn
  have h : ‖(b-1)*D‖ ≤ D/8192 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ D by linarith)]
  have he : ‖b*(y+D)‖ ≤ D/3 + D/8192 := by
    rw [show b*(y+D) = (b*y+D)+(b-1)*D by ring]
    exact (norm_add_le ..).trans (add_le_add hy h)
  rw [norm_mul] at he
  nlinarith [norm_nonneg (y+(D:ℂ))]

theorem right (hf : f ∈ baseClass) (hd : 1 ≤ D)
    (hy : ‖transit f y+D‖ ≤ D/2) : 0 < y.re := by
  let A := coeff f
  let t := transit f y
  have ha := disk_coeff hf
  have h₁ := (abs_le.mp ((Complex.abs_re_le_norm _).trans ha)).1
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans ha)
  have h₃ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hy)).2
  have h₄ := abs_le.mp ((Complex.abs_im_le_norm _).trans hy)
  norm_num [Complex.mul_re,Complex.mul_im] at h₁ h₂ h₃ h₄
  have hl : (A*t).re < 0 := by
    change (coeff f * transit f y).re < 0
    rw [Complex.mul_re]
    nlinarith [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ (coeff f).re),
      mul_nonneg (show 0 ≤ (coeff f).im+1 by linarith)
        (show 0 ≤ (transit f y).im+D/2 by linarith),
      mul_nonneg (show 0 ≤ 1-(coeff f).im by linarith)
        (show 0 ≤ D/2-(transit f y).im by linarith)]
  have hn : A*t ≠ 0 := by intro h; rw [h] at hl; simp at hl
  have hg : y = -(A*t)⁻¹ := (transit_involution hf y).symm
  rw [hg,Complex.neg_re,Complex.inv_re]
  exact neg_pos.mpr (div_neg_of_neg_of_pos hl (Complex.normSq_pos.mpr hn))

end LeanLibrary.ReturningHalfPlane
