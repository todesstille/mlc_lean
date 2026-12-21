module

public import LeanLibrary.ComplexDynamics.CriticalShot.Result
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear

/-! Uniform disks of escaping phases near the cusp. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticShot

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

theorem analytic_orbit (m : ℕ) (u : ℂ) :
    AnalyticAt ℂ (fun a => orbit Qzero a m) u := by
  induction m with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [orbit_step,Qzero]
    have ha : AnalyticAt ℂ (fun a => turn a * orbit Qzero a n) u :=
      (analyticAt_const.fun_mul analyticAt_id).cexp'.fun_mul ih
    exact ha.fun_add (analyticAt_const.fun_mul (ha.fun_pow _))

theorem analytic_shot (hp : Input Qzero (angle m t))
    (hne : orbit Qzero (angle m t) m ≠ 0) : AnalyticAt ℂ (shot Qzero m) t := by
  have hn : (m:ℂ)-t ≠ 0 := by
    intro he
    exact hp.nonzero (by rw [angle,he,inv_zero])
  have ha : AnalyticAt ℂ (angle m) t :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv hn
  have hh := (analytic_orbit m _).comp ha
  exact ((analyticAt_const.fun_mul hh).fun_inv (mul_ne_zero (coeff_ne hp.base) hne)).neg

theorem quadratic_coeff : coeff Qzero = 27/16 := by
  rw [coeff,QuadraticDisplacement.quadratic_slope,
    (((hasDerivAt_id' (0:ℂ)).const_mul (27/16)).const_add 1).deriv,mul_one]

/-- Expressing the parameter orbit in the reciprocal coordinate. -/
def start (a u : ℂ) := -(turn a)^2 / u + turn a/2

theorem start_shot (a : ℂ) (m : ℕ) :
    start a (reciprocal Qzero (orbit Qzero a m)) =
      (quadraticMap (param a))^[m] (param a) := by
  have he := (affine_conjugacy a).iterate_right m criticalValue
  rw [affine_critical] at he
  rw [← he,start,reciprocal,quadratic_coeff,div_neg,neg_div,neg_neg,div_inv_eq_mul]
  unfold LiftedFamily.affine LiftedFamily.scale orbit CriticalOrbit.post
  ring

theorem stays (ha : param a ∈ mandelbrotSet) (m n : ℕ) :
    ‖(quadraticMap (param a))^[n] (start a (reciprocal Qzero (orbit Qzero a m)))‖ ≤ 2 := by
  have hm := mem_mandelbrotSet_iff.mp ha
  have h₀ : param a ∈ ExteriorLogarithm.filled (param a) := by
    simpa [quadraticMap] using (filled_iter_iff (param a) 0 1).mpr hm
  rw [start_shot,← iterate_add_apply]
  exact radius_two ha ((filled_iter_iff _ _ _).mpr h₀)

end LeanLibrary.QuadraticShot
