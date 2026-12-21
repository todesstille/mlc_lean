module

public import LeanLibrary.ComplexDynamics.TransitOrigin.Result

/-! The Green function in the canonical phase coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitGreen

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

def trace (z : ℂ) := target (canonical z)

def green (z : ℂ) := potential (param 0) (trace z)

def scaled (n : ℕ) (z : ℂ) := 2^n * parameterHeight (plane n z)

theorem at_cusp : param 0 = 1/4 := by
  rw [param,CardioidPortrait.cardioidParam,turn_jet.2.1]
  norm_num

theorem finite_time (n : ℕ) (z : ℂ) :
    scaled n z = potential (plane n z) (turn (angle n z) * target (picture n z)) := by
  rw [← orbit_picture,iterate_succ_apply,quadraticMap_zero_right,scaled,parameterHeight,
    plane,quadratic_height]

theorem trace_step (z : ℂ) : trace (z+1) = quadraticMap (param 0) (trace z) := by
  rw [trace,TransitOrigin.recurrence,Qzero,trace,target,target,at_cusp,quadraticMap]
  ring

theorem positive_shift (z : ℂ) : green (z+1) = 2 * green z := by
  rw [green,green,trace_step]
  simpa using quadratic_height (param 0) (trace z) 1

theorem continuous_trace : Continuous trace := by
  have hh := TransitOrigin.entire.continuous
  unfold trace target
  fun_prop

theorem continuous_green : Continuous green :=
  (continuous_potential (param 0)).comp continuous_trace

theorem nonnegative (z : ℂ) : 0 ≤ green z :=
  Polynomial.dynamicalGreen_nonneg (by simp) _

theorem positive_line (hz : z.im = -Real.pi) : 0 < green z := by
  obtain ⟨j,hj⟩ := escapes_line (Ultrafilter.of_le _) hz
  change 2 < ‖(quadraticMap (param 0))^[j] (trace z)‖ at hj
  have hu : 2 * ‖param 0‖ ≤ ‖(quadraticMap (param 0))^[j] (trace z)‖^2 := by
    rw [show ‖param 0‖ = 1/4 by rw [at_cusp,norm_div,norm_one];norm_num]
    nlinarith
  have hh := height_lower hj.le hu
  rw [quadratic_height] at hh
  have hp := Real.log_pos (show 1 < ‖(quadraticMap (param 0))^[j] (trace z)‖/2 by linarith)
  exact pos_of_mul_pos_right (hp.trans_le hh) (by positivity)

end LeanLibrary.TransitGreen
