module

public import LeanLibrary.ComplexDynamics.TransitWindow.Result

/-! Rescale the analytic upper chart from the critical height. -/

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

/-- Start at the critical height, so every domain is the same open half-plane. -/
def half := {w : ℂ | 0 < w.re}
def input (e : ℂ) (b : ℝ) (w : ℂ) := e * Complex.exp (-(w / (b:ℂ)))
def chart (c e : ℂ) (b : ℝ) (w : ℂ) := highPoint c (basinSeries c) (input e b w)

theorem half_open : IsOpen half := isOpen_lt continuous_const continuous_re
theorem half_convex : Convex ℝ half := convex_halfSpace_gt reLm.isLinear _

theorem input_norm (he : ‖e‖ = 1) (b : ℝ) (w : ℂ) :
    ‖input e b w‖ = Real.exp (-(w.re/b)) := by
  rw [input,norm_mul,he,one_mul,Complex.norm_exp,neg_re,div_ofReal_re]

theorem punctured (he : ‖e‖ = 1) (hb : 0 < b) (hw : w ∈ half) :
    input e b w ∈ puncturedBall := by
  have hp := div_pos (show 0 < w.re from hw) hb
  refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [input_norm he,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hp
  · intro hn
    have hh := input_norm he b w
    rw [show input e b w = 0 from hn,norm_zero] at hh
    exact (Real.exp_pos _).ne hh

theorem regular (he : ‖e‖ = 1) (hb : 0 < b) (c : ℂ) :
    AnalyticOnNhd ℂ (chart c e b) half := by
  apply (high_analytic (basin_series c)).comp _ (fun _ hw => punctured he hb hw)
  intro w _
  unfold input
  fun_prop

theorem energy (he : ‖e‖ = 1) (hb : 0 < b) (hw : w ∈ half) :
    potential c (chart c e b w) = potential c 0 + w.re/b := by
  rw [chart,high_potential (basin_series c) (punctured he hb hw),
    targetHeight,input_norm he,Real.log_exp,sub_neg_eq_add]

end LeanLibrary.BottcherWindow
