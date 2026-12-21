module

public import LeanLibrary.ComplexDynamics.HornNormalization.Strip
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Budget. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornNormalization

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

/-- Primitive majorizing the accumulated inverse-square error on any segment. -/
def budget (R x : ℝ) := x / (R * (R + |x|))

theorem allowance (hR : 0 < R) (x : ℝ) : |budget R x| ≤ 1 / R := by
  rw [budget,abs_div,abs_of_pos (show 0 < R * (R + |x|) by positivity)]
  rw [div_le_div_iff₀ (by positivity) hR]
  nlinarith [sq_nonneg R]

theorem increment {x y : ℝ} (hR : 0 < R) (hy : x + 1/2 ≤ y) :
    1/2 ≤ (budget R y - budget R x) * ((R + |x|) * (R + |y|)) := by
  have ht : 0 ≤ y * |x| - x * |y| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ y by linarith)]
      exact le_of_eq (by ring)
    rcases le_total y 0 with hz|hz
    · rw [abs_of_nonpos hx,abs_of_nonpos hz]
      exact le_of_eq (by ring)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _)).trans
        (mul_nonneg hz (abs_nonneg _)))
  have ha : 0 < R + |x| := by positivity
  have hb : 0 < R + |y| := by positivity
  rw [budget,budget]
  field_simp
  nlinarith

theorem stride (hz : 4 ≤ ‖z‖) : 2 ≤ ‖z-1‖ ∧ ‖z‖ ≤ 2*‖z-1‖ ∧
    ‖(z-1)⁻¹‖ ≤ 1/2 ∧ z.re+1/2 ≤ (forward z).re ∧ (forward z).re ≤ z.re+2 := by
  have h := norm_sub_norm_le z 1
  rw [norm_one] at h
  have hb : 2 ≤ ‖z-1‖ := by linarith
  have hc : ‖(z-1)⁻¹‖ ≤ 1/2 := by
    rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  refine ⟨hb,by linarith,hc,?_⟩
  have hh := abs_le.mp ((abs_re_le_norm _).trans hc)
  simp only [forward,add_re,one_re]
  constructor <;> linarith

theorem charge (hR : 4 ≤ R) (hz : R ≤ ‖z‖) :
    ‖(z-1)⁻¹‖ ^ 2 ≤ 48 * (budget R (forward z).re - budget R z.re) := by
  obtain ⟨hb,hc,_,hy,hy'⟩ := stride (hR.trans hz)
  have he := increment (by linarith : 0 < R) hy
  have ha : R+|z.re| ≤ 2*‖z‖ := by linarith [abs_re_le_norm z]
  have hg : R+|(forward z).re| ≤ 3*‖z‖ := by
    rcases abs_cases (forward z).re with ⟨hh,_⟩|⟨hh,_⟩ <;>
      linarith [abs_le.mp (abs_re_le_norm z)]
  have hp : 0 < (R+|z.re|)*(R+|(forward z).re|) := by have : 0 < R := (by linarith); positivity
  have hh : 0 < budget R (forward z).re - budget R z.re := pos_of_mul_pos_left
    (by linarith : 0 < _ * ((R+|z.re|)*(R+|(forward z).re|))) hp.le
  have hf : (R+|z.re|)*(R+|(forward z).re|) ≤ 24 * ‖z-1‖^2 := by
    have HR : 0 < R := by linarith
    calc
      _ ≤ (4*‖z-1‖)*(6*‖z-1‖) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  rw [norm_inv,inv_pow,← one_div,div_le_iff₀ (by have : 0 < ‖z-1‖ := (by linarith); positivity)]
  linarith [mul_le_mul_of_nonneg_left hf hh.le]

end LeanLibrary.HornNormalization
