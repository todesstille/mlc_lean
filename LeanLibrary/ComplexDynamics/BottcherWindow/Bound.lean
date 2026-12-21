module

public import LeanLibrary.ComplexDynamics.BottcherWindow.Chart

/-! BottcherWindow — Bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BottcherWindow

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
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

theorem real_point (c e : ℂ) (hb : 0 < b) (a : ℝ) :
    chart c e b ((b * (a-potential c 0) : ℝ) : ℂ) = upperRay c e a := by
  have he : input e b ((b * (a-potential c 0) : ℝ) : ℂ) = rayInput c e a := by
    rw [input,ofReal_mul,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hb.ne'),
      ← ofReal_neg,← ofReal_exp,rayInput,radiusPoint,basinRadius,
      neg_sub,show potential c 0 - a = -a - -potential c 0 by ring,
      Real.exp_sub,ofReal_div,mul_div_assoc]
  rw [chart,he,upperRay]

theorem growth (he : ‖e‖ = 1) (hb : 0 < b) (hw : w ∈ half) :
    ‖chart c e b w‖ ≤ 4 * Real.exp (potential c 0 + w.re/b) := by
  have hh := (basin_series c).bound _ (punctured he hb hw).1
  rw [chart,highPoint,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (basin_range c).1,basinRadius,input_norm he,← Real.exp_add,← neg_add,
    Real.exp_neg,div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem one_factor (n k : ℕ) : 1 ≤ factor n k := one_le_pow₀ (by norm_num)
theorem pos_factor (n k : ℕ) : 0 < factor n k := zero_lt_one.trans_le (one_factor n k)

theorem bound (he : ‖e‖ = 1) (hw : w ∈ half) (hh : height n t k 0 ≤ a)
    (hr : w.re ≤ r) :
    ‖chart (plane n t) e (factor n k) w‖ ≤ 4 * Real.exp (a+r) := by
  have hp : 0 ≤ potential (plane n t) 0 :=
    Polynomial.dynamicalGreen_nonneg (by simp) _
  have hx : potential (plane n t) 0 ≤ a :=
    (le_mul_of_one_le_left hp (one_factor n k)).trans hh
  refine (growth he (pos_factor _ _) hw).trans ?_
  have hi := div_le_self (show 0 ≤ w.re from le_of_lt hw) (one_factor n k)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add hx (hi.trans hr))) (by norm_num)

end LeanLibrary.BottcherWindow
