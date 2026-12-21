module

public import LeanLibrary.ComplexDynamics.ParameterIncrement.Shrink
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Separation
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Motion
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Twist
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Factor
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Branch
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Analytic
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Zero
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Continue
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Extension
public import LeanLibrary.ComplexDynamics.ParameterIncrement.Bound

public section
noncomputable section

namespace LeanLibrary.ParameterIncrement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds

variable {r : ℝ} {h : ℂ → ℂ} {z : ℂ}

theorem range_exists : ∃ r : ℝ, ParamRange r := param_exists angle_radius

theorem log_on_circle (hr : ParamRange r) (hh : h ∈ baseClass)
    (hz : z ∈ sphere (0 : ℂ) circleR) :
    AnalyticOnNhd ℂ (paramLog h z) (ball 0 r) := by
  intro a ha
  obtain ⟨hl,hn,hne⟩ := circle_separation hr hh hz ha
  have hw := hr.range ha
  have hs := fixed_analytic hr.toSmallAngles hh ha
  have hu := moving_cofactor hh hw hn hne hs (parameter_twist hh hl hw)
  obtain ⟨hd,hb⟩ := parameter_branch hh hw hl
  exact moving_log hs hu hd hb

theorem continued_data (hr : ParamRange r) (hh : h ∈ baseClass)
    (hz : z ∈ sphere (0 : ℂ) circleR) :
    AnalyticOnNhd ℂ (continued h z) (ball 0 r) ∧
    ∀ a ∈ ball (0 : ℂ) r, ‖continued h z a‖ ≤ 1920 := by
  have ha := continued_analytic (log_on_circle hr hh hz)
  refine ⟨ha,close_hole hr.pos ha ?_⟩
  intro a hat hn
  rw [continued_eq (log_zero hh z) hn]
  exact increment_bounded (from_angles hr.toSmallAngles hh hat hn)
    (circle_separation hr hh hz hat).1

end LeanLibrary.ParameterIncrement
