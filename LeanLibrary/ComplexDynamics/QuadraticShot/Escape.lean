module

public import LeanLibrary.ComplexDynamics.QuadraticShot.Physical
public import LeanLibrary.ComplexDynamics.QuadraticDisplacement.Linear

/-! QuadraticShot — Escape. -/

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

/-- Explicit escape at the limiting quadratic. -/
theorem parabolic_orbit (hs : 0 < s) (n : ℕ) :
    ∃ b : ℝ, (quadraticMap (param 0))^[n] (start 0 (-(s:ℂ))) = (b:ℂ) + 1/2 ∧
      1/s + n*(1/s)^2 ≤ b := by
  induction n with
  | zero =>
    refine ⟨1/s,?_,by simp⟩
    simp [start,turn_jet.2.1]
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := ih
    refine ⟨b+b^2,?_,?_⟩
    · rw [iterate_succ_apply',hb,quadraticMap,param,cardioidParam,turn_jet.2.1]
      push_cast;ring
    · have h : 1/s ≤ b := by linarith [show 0 ≤ (n:ℝ)*(1/s)^2 by positivity]
      rw [Nat.cast_succ];nlinarith [show 0 < 1/s by positivity]

theorem escapes (hs : 0 < s) :
    ∃ n : ℕ, 2 < ‖(quadraticMap (param 0))^[n] (start 0 (-(s:ℂ)))‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (1/s)^2)
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨b,he,hb⟩ := parabolic_orbit hs n
  refine ⟨n,?_⟩
  rw [he]
  apply lt_of_lt_of_le _ (re_le_norm _)
  simp only [add_re,ofReal_re,one_div,inv_re]
  norm_num
  linarith [show 0 < 1/s by positivity]

theorem escape_window {u : ℂ} (hu : u ≠ 0)
    (he : 2 < ‖(quadraticMap (param 0))^[n] (start 0 u)‖) :
    ∃ r > 0, ∀ a v : ℂ, ‖a‖ < r → dist v u < r →
      2 < ‖(quadraticMap (param a))^[n] (start a v)‖ := by
  have hc : ContinuousAt (fun p : ℂ × ℂ =>
      (quadraticMap (param p.1))^[n] (start p.1 p.2)) (0,u) := by
    clear he
    induction n with
    | zero =>
      simp only [iterate_zero_apply,start,turn]
      fun_prop (disch := exact hu)
    | succ k ih =>
      simp only [iterate_succ_apply',quadraticMap,param,cardioidParam,turn] at *
      fun_prop
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    (hc.norm.tendsto.eventually (lt_mem_nhds he))
  refine ⟨r,hr,fun a v ha hv => h (y := (a,v)) ?_⟩
  simpa only [Prod.dist_eq,dist_zero_right,max_lt_iff] using And.intro ha hv

end LeanLibrary.QuadraticShot
