module

public import LeanLibrary.ComplexDynamics.RayCutTest.Avoids

/-! RayCutTest — Lengths. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayCutTest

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
variable {P A : J → ℂ} {c x y u z : ℂ} {a b t : ℝ} {j n : ℕ}

theorem short (hx : x ∈ K) : ‖x‖ < 4 := by
  have hh := (abs_le.mp (GreenError.height_error 0 (1/4) x)).1
  simp only [GreenError.heightApprox,pow_zero,one_mul,iterate_zero_apply,GreenError.logSize,
    GreenError.logCost,potential_zero.mpr hx] at hh
  have hr : Real.log (max 1 ‖x‖) ≤ Real.log (2+‖(1/4:ℂ)‖) := by linarith
  have hk := (Real.log_le_log_iff (by positivity) (by positivity)).mp hr
  norm_num [norm_div] at hk
  linarith [le_max_right (1:ℝ) ‖x‖]

theorem far (hc : ‖c‖ ≤ 1) (ht : potential c 0 < Real.log 16) :
    5 < ‖upperRay c 1 (Real.log 16)‖ := by
  let v := upperRay c 1 (Real.log 16)
  have hl := (abs_le.mp (GreenError.height_error 0 c v)).2
  simp only [GreenError.heightApprox,pow_zero,one_mul,iterate_zero_apply,GreenError.logSize,
    GreenError.logCost,show potential c v = Real.log 16 from upper_height norm_one ht] at hl
  change 5 < ‖v‖
  by_contra! h
  have hm : Real.log 16 ≤ Real.log ((2+‖c‖)*max 1 ‖v‖) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have hj := (Real.log_le_log_iff (by norm_num) (by positivity)).mp hm
  have hg := mul_le_mul (show 2+‖c‖ ≤ 3 by linarith)
    (show max 1 ‖v‖ ≤ 5 from max_le (by norm_num) h) (by positivity) (by norm_num)
  linarith

theorem segment_time (h : a ≤ b) (u : J) : Path.segment a b u ∈ Icc a b := by
  rw [← segment_eq_Icc h,← Path.range_segment]
  exact mem_range_self u

theorem middle (hx : x.im = 0) (s : J) :
    (Path.segment (-x) x s).im = 0 ∧ ‖Path.segment (-x) x s‖ ≤ ‖x‖ := by
  constructor
  · simp [Path.segment_apply,AffineMap.lineMap_apply_module,hx]
  · have hh := (convex_closedBall (0:ℂ) ‖x‖).segment_subset (x := -x) (y := x)
      (by simp) (by simp)
    rw [← Path.range_segment] at hh
    exact mem_closedBall_zero_iff.mp (hh (mem_range_self s))

end LeanLibrary.RayCutTest
