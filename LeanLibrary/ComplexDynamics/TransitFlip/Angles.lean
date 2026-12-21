module

public import LeanLibrary.ComplexDynamics.SmallAngularAccess.Result

/-! Exact half-turn tests on periodic primary rays. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitFlip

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

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

def labelAt (q m : ℕ) := direction ((2:ℝ)^m * firstAngle q)

theorem at_step (p m : ℕ) :
    labelAt p m = squareIter m (firstDirection p) := by
  simpa only [labelAt,firstDirection,squareIter,Nat.cast_pow,Nat.cast_ofNat] using
    direction_mul (firstAngle p) ((2:ℕ)^m)

theorem last_step {p : ℕ} (hp : 1 < p) :
    squareIter (p-1) (firstDirection p) = -direction (firstAngle p/2) := by
  have he : 1 < (2:ℝ)^p := one_lt_pow₀ (by norm_num) (by omega)
  have ht : (2:ℝ)^(p-1) * firstAngle p = firstAngle p/2 + 1/2 := by
    have hu : (2:ℝ)^p = 2^(p-1)*2 := by
      conv => lhs;rw [← Nat.sub_add_cancel (by omega : 1 ≤ p),pow_succ]
    unfold firstAngle
    have hn : (2:ℝ)^p - 1 ≠ 0 := by linarith
    field_simp
    linarith
  rw [← at_step,labelAt,ht,DistinctLandingDensity.half_turn]

theorem flip_at {p n : ℕ} (hp : 1 < p) (h : ∃ a : ℕ, n + m + 1 = (a+1)*p) :
    squareIter n (labelAt p m) = -direction (firstAngle p/2) := by
  obtain ⟨a,ha⟩ := h
  have he : n + m = (p-1)+a*p := by rw [Nat.succ_mul] at ha;omega
  have hh : periodicDirection (a*p) (firstDirection p) :=
    ParabolicRayPeriod.repeat_direction (RayDescent.side_period hp (mem_insert _ _))
  rw [at_step,← power_add,he,power_add,hh.2,last_step hp]

theorem scale (hq : Tendsto q atTop atTop) :
    Tendsto (fun i => (2:ℝ)^(q i)*firstAngle (q i)) atTop (𝓝 1) := by
  have hh : Tendsto (fun i => q i - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hq.eventually (eventually_ge_atTop (n+1))] with i hi
    omega
  apply (angle_scale hh).congr'
  filter_upwards [hq.eventually (eventually_ge_atTop 1)] with i hi
  simp only [TransitWindow.factor,mul_one,Nat.sub_add_cancel hi]

theorem large (hq : Tendsto (fun i => q i - l i) atTop atTop)
    {a : ℝ} (ha : 0 < a) (hh : Tendsto (fun i => (2:ℝ)^(l i)*ρ i) atTop (𝓝 a)) :
    Tendsto (fun i => (2:ℝ)^(q i)*ρ i) atTop atTop := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hq
  apply (hp.atTop_mul_pos ha hh).congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [comp_apply,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp hi).le]

end LeanLibrary.TransitFlip
