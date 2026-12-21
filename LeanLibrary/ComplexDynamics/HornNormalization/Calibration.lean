module

public import LeanLibrary.ComplexDynamics.HornNormalization.Reference
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Calibration. -/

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

theorem calibrated {x : ℕ → ℝ} {a b : ℂ} (hx : ∀ m, x m ≠ 0)
    (hu : Tendsto (fun m => u m + (x m : ℂ)⁻¹) atTop (𝓝 a))
    (hv : Tendsto (fun m => u m * (|x m| : ℝ)) atTop (𝓝 b))
    (hb : b * -I ∈ slitPlane) :
    Tendsto (fun m => timer (u m) - (limitTime (x m) : ℂ)) atTop (𝓝 (a - log (b * -I))) := by
  have hp := hv.mul_const (-I)
  refine (hu.sub (hp.clog hb)).congr' ?_
  filter_upwards [hp.eventually_ne (slitPlane_ne_zero hb)] with m hm
  have hn : u m * -I ≠ 0 := by
    intro he
    apply hm
    rw [mul_right_comm,he,zero_mul]
  simp only [timer,limitTime,Real.log_pow]
  rw [mul_right_comm (u m) _ (-I),log_mul_ofReal _ (abs_pos.mpr (hx m)) _ hn,Real.log_abs]
  push_cast
  ring

theorem timer_left (t : ℂ) :
    Tendsto (fun m : ℕ => timer (position (t-m)) - (limitTime (out m):ℂ))
      atTop (𝓝 (t-base - log I)) := by
  have ho : Tendsto out atTop (𝓝 0) := slow_end (Ultrafilter.of_le _)
  have he : Tendsto (fun m : ℕ => position (t-m) * (|out m| : ℝ)) atTop (𝓝 (-1)) := by
    have H := ((earlier_gap t).mul ho.ofReal).sub_const 1
    rw [ofReal_zero,mul_zero,zero_sub] at H
    refine H.congr' (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [abs_of_pos (out_pos m),add_mul,inv_mul_cancel₀ (ofReal_ne_zero.mpr (out_pos m).ne'),
      add_sub_cancel_right]
  simpa only [neg_mul,one_mul,neg_neg] using
    (calibrated (fun m => (out_pos m).ne') (earlier_gap t) he
      (by simp [Complex.mem_slitPlane_iff]))

theorem timer_right (t : ℂ) (ht : trace t ∈ basin) :
    Tendsto (fun m : ℕ => timer (position (t+m)) - (limitTime (entry m):ℂ))
      atTop (𝓝 (coord (trace t) - log (-I))) := by
  have he : Tendsto (fun m : ℕ => position (t+m) * (|entry m| : ℝ)) atTop (𝓝 1) := by
    have H := ((later_gap t ht).mul entry_zero.ofReal).neg.add_const 1
    rw [ofReal_zero,mul_zero,neg_zero,zero_add] at H
    refine H.congr' (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [abs_of_neg (entry_estimate m).2,ofReal_neg,add_mul,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr (entry_estimate m).2.ne)]
    ring
  simpa only [one_mul] using
    (calibrated (fun m => (entry_estimate m).2.ne) (later_gap t ht) he
      (by simp [Complex.mem_slitPlane_iff]))

theorem price :
    Tendsto (fun m : ℕ => (limitTime (out m):ℂ) - limitTime (entry m) + m + m)
      atTop (𝓝 1) := by
  have ho : Tendsto out atTop (𝓝 0) := slow_end (Ultrafilter.of_le _)
  have h := (ho.sub entry_zero).const_mul 8
  rw [sub_zero,mul_zero] at h
  have ht : Tendsto (fun m : ℕ => limitTime (out m) - limitTime (entry m) + m + m)
      atTop (𝓝 (1:ℝ)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h
    rw [Real.dist_eq]
    exact limiting_passage le_rfl (out_limit m) (out_pos m) m
  simpa using ht.ofReal

def horn (t : ℂ) := coord (trace t) - 1

theorem measure (ht : trace t ∈ basin) :
    Tendsto (fun m : ℕ => timer (position (t+m)) - timer (position (t-m)) - ↑(2*m))
      atTop (𝓝 (horn t - t)) := by
  have h := ((timer_right t ht).sub (timer_left t)).sub price
  rw [show coord (trace t) - log (-I) - (t - base - log I) - 1 = horn t - t by
    rw [log_neg_I, log_I, base,kappa,horn]; ring] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  push_cast
  ring

end LeanLibrary.HornNormalization
