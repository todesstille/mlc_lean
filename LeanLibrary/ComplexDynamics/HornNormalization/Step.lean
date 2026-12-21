module

public import LeanLibrary.ComplexDynamics.HornNormalization.Budget
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Step. -/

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

theorem stays_above (hz : 4 ≤ ‖z‖) (hi : 0 < z.im) : 0 < (forward z).im := by
  have hh : 1 < normSq (z-1) := by
    rw [← Complex.sq_norm]
    nlinarith [(stride hz).1]
  rw [forward,add_im,add_im,one_im,add_zero,inv_im,sub_im,one_im,sub_zero]
  rw [neg_div,← sub_eq_add_neg,sub_div' (by linarith : normSq (z-1) ≠ 0)]
  exact div_pos (by nlinarith) (by linarith)

theorem log_product {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x*y) = log x + log y := by
  have hn {a : ℂ} (ha : 0 < a.re) : a ≠ 0 := by
    intro he; simp [he] at ha
  have hb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have hc := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  exact (log_mul_eq_add_log_iff (hn hx) (hn hy)).mpr ⟨by linarith, by linarith⟩

theorem step_error (hz : 4 ≤ ‖z‖) (hi : 0 < z.im) :
    ‖timer (forward z) - timer z - 1‖ ≤ ‖(z-1)⁻¹‖ ^ 2 := by
  have hh := (stride hz).2.2.1
  have hp : 0 < (1+(z-1)⁻¹).re := by
    rw [add_re,one_re]; linarith [(abs_le.mp ((abs_re_le_norm _).trans hh)).1]
  have hq : 0 < (z * -I).re := by simpa
  have hm : forward z * -I = (z * -I)*(1+(z-1)⁻¹) := by
    have hn : z-1 ≠ 0 := norm_pos_iff.mp (by linarith [(stride hz).1])
    rw [forward]
    field_simp
    ring
  rw [timer,hm,log_product hq hp,timer,show
    forward z - (log (z * -I) + log (1+(z-1)⁻¹)) - (z - log (z * -I)) - 1 =
    (z-1)⁻¹ - log (1+(z-1)⁻¹) by rw [forward];ring,norm_sub_rev]
  refine (norm_log_one_add_sub_self_le (by linarith : ‖(z-1)⁻¹‖ < 1)).trans ?_
  have hi' : (1-‖(z-1)⁻¹‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  linarith [mul_le_mul_of_nonneg_left hi' (sq_nonneg ‖(z-1)⁻¹‖)]

end LeanLibrary.HornNormalization
