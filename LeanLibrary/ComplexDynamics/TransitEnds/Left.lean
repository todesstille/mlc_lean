module

public import LeanLibrary.ComplexDynamics.IncomingCompactness.Result

/-! The critical transit profile tends to the parabolic fixed point outside a rightward strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitEnds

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

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

theorem left_bound : ∃ B > (0:ℝ), ∀ z : ℂ, z.re ≤ 0 ∨ 2*Real.pi < |z.im| → ‖trace z‖ < B := by
  obtain ⟨C,hC,h⟩ := TransitGreen.upper (2*Real.pi)
  refine ⟨2 * Real.exp C,by positivity,fun z hz => ?_⟩
  have hh : green z < C := by
    rcases (TransitGreen.nonnegative z).eq_or_lt with he|he
    · exact he ▸ hC
    obtain ⟨hl,hu⟩ := strip he
    have him : |z.im| ≤ 2*Real.pi := abs_le.mpr ⟨by linarith,by linarith [Real.pi_pos]⟩
    have hr := hz.resolve_right him.not_gt
    have ha : 1 ≤ (2:ℝ)^(-z.re) :=
      Real.one_le_rpow (by norm_num) (neg_nonneg.mpr hr)
    exact (le_mul_of_one_le_left he.le ha).trans_lt (h z him)
  rcases le_or_gt 2 ‖trace z‖ with hr|hr
  · have hb := height_lower (c := (1:ℂ)/4) hr (by
      have hh' : ‖(1:ℂ)/4‖ = 1/4 := by norm_num [norm_div]
      rw [hh'];nlinarith)
    rw [green,at_cusp] at hh
    have he := (Real.log_lt_iff_lt_exp (by linarith : 0 < ‖trace z‖ / 2)).mp (hb.trans_lt hh)
    linarith
  linarith [Real.one_lt_exp_iff.mpr hC]

theorem iterate (z : ℂ) (n : ℕ) : Q^[n] (trace z) = trace (z+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,Nat.cast_succ,← add_assoc,trace_step,at_cusp]

theorem translate_dist (z : ℂ) : dist (trace (z+1)) (trace z) = dist (trace z) (1/2)^2 := by
  rw [trace_step,at_cusp,dist_eq_norm,dist_eq_norm,← norm_pow,quadraticMap]
  congr 1
  ring

theorem small (hR : 1 < R) (hb : MapsTo trace (ball z R) (ball (0:ℂ) b)) :
    dist (trace z) (1/2)^2 ≤ 2*b/R := by
  have hd : Differentiable ℂ trace := by
    have hh := TransitOrigin.entire
    unfold trace MirrorLine.target
    fun_prop
  have he : dist (z+1) z = 1 := by simp
  have hx := RadialOscillation.local_oscillation hd.differentiableOn hb
    (zero_lt_one.trans hR) (mem_ball.mpr (he.trans_lt hR))
  rwa [translate_dist,he,mul_one] at hx

end LeanLibrary.TransitEnds
