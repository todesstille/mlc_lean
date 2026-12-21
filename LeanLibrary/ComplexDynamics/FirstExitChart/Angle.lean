module

public import LeanLibrary.ComplexDynamics.FirstExitChart.Witness

/-! FirstExitChart — Angle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstExitChart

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

theorem power_limit (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => factor (d n) 1) atTop atTop := by
  simp only [factor,Nat.mul_one]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_atTop_mono (fun n => Nat.le_succ (d n)) hd)

theorem angle_scale (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => factor (d n) 1 * firstAngle (d n+1)) atTop (𝓝 1) := by
  have hb : Tendsto (fun n => factor (d n) 1-1) atTop atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [(power_limit hd).eventually (eventually_ge_atTop (r+1))] with i hi
    exact le_sub_iff_add_le.mpr hi
  have ha := hb.inv_tendsto_atTop
  have hh := ha.const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(power_limit hd).eventually (eventually_gt_atTop 1)] with n hn
  have he : firstAngle (d n+1) = 1/(factor (d n) 1-1) := by
    simp [firstAngle,factor]
  rw [he,Pi.inv_apply]
  have hm := sub_ne_zero.mpr (ne_of_gt hn)
  field_simp
  ring

def displacement (a : ℝ) (n : ℕ) :=
  -((factor n 1 * firstAngle (n+1) * a : ℝ) : ℂ) * (2 * Real.pi * Complex.I)

theorem exact_angle (a : ℝ) (n : ℕ) :
    direction (a * firstAngle (n+1)) =
      Complex.exp (displacement a n / (factor n 1:ℂ)) := by
  have hh := ofReal_ne_zero.mpr (pos_factor n 1).ne'
  rw [direction,displacement,ofReal_mul,ofReal_mul,ofReal_mul]
  congr 1
  field_simp

theorem displaced (hd : Tendsto d atTop atTop) (a : ℝ) :
    Tendsto (fun n => displacement a (d n)) atTop (𝓝 (-(a:ℂ) * (2 * Real.pi * Complex.I))) := by
  have ha := (angle_scale hd).mul_const a
  rw [one_mul] at ha
  exact (continuous_ofReal.continuousAt.tendsto.comp ha).neg.mul_const _

end LeanLibrary.FirstExitChart
