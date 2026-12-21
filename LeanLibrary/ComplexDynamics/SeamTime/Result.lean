module

public import LeanLibrary.ComplexDynamics.SeamTime.Control

/-! Transport the seam estimates along an arbitrary finite lifted chain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamTime

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ}

/-- Estimates at the starting seam and on the angle. -/
structure Control (h : ℂ → ℂ) (a : ℂ) (R ρ : ℝ) (W : ℂ → ℂ) : Prop where
  start : Incoming a R ρ (liftMap h a) W
  input : Input h a
  angle : precision*‖a‖ ≤ 1
  step : ∀ z ∈ strip, ‖error (liftMap h a) (W z)‖ ≤ 1/4
  length : 2*(R+1) ≤ a⁻¹.re

/-- All restrictions here are on the input of a step. -/
structure Chain (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (z : ℂ) (u : ℕ → ℂ) (n : ℕ) : Prop where
  mem : z ∈ strip
  init : u 0 = W z
  orbit : ∀ i < n, u (i+1) = liftMap h a (u i)
  safe : ∀ i < n, Safe a (u i)
  shift : ∀ i < n, ‖error (liftMap h a) (u i)‖ ≤ 1/4

def totalBound := deviation 6 + 65*timeBound

theorem Control.period (m : Control h a R ρ W) (hn : (n:ℝ) ≤ a⁻¹.re) : n*‖a‖ ≤ 1 := by
  have ht := hn.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have he := mul_le_mul_of_nonneg_right ht (norm_nonneg a)
  rwa [norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr m.input.nonzero)] at he

theorem Control.relative_time (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ) ≤ a⁻¹.re) (hw : w ∈ strip) (ht : |z.im-w.im| * ‖a‖ ≤ 6) :
    ‖time (coefficient h a) a (u n) - time (coefficient h a) a (W w) -
      ((n:ℂ)+z-w)‖ ≤ totalBound := by
  have hl := travel m.input m.angle c.orbit c.safe c.shift
  rw [c.init] at hl
  have hr := m.start.compare m.input m.angle m.step c.mem hw
  have hb : deviation (|z.im-w.im| * ‖a‖) ≤ deviation 6 := by
    unfold deviation timeBound; gcongr
  have hs : timeBound*(n*‖a‖+64) ≤ 65*timeBound := by
    have hu := m.period hn
    unfold timeBound
    linarith
  let f := time (coefficient h a) a
  have he : f (u n)-f (W w)-(n+z-w) =
      (f (W z)-z-(f (W w)-w))+(f (u n)-f (W z)-n) := by ring
  exact (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add (hr.trans hb) (hl.trans hs)))

theorem Control.absolute_time (m : Control h a R ρ W) (c : Chain h a W z u n)
    (hn : (n:ℝ) ≤ a⁻¹.re) (ht : |z.im| * ‖a‖ ≤ 6) :
    ‖time (coefficient h a) a (u n) - ((n:ℂ)+z)‖ ≤ totalBound + startBound R := by
  have hw : AbelSeam.midpoint ∈ strip := by norm_num [strip,AbelSeam.midpoint]
  have he : AbelSeam.midpoint.im = 0 := by norm_num [AbelSeam.midpoint]
  have hr := m.relative_time c hn hw (by rwa [he,sub_zero])
  have hs := m.start.start m.input m.length
  let f := time (coefficient h a) a
  let y := AbelSeam.midpoint
  have ha : f (u n)-(n+z) = (f (u n)-f (W y)-(n+z-y)) + (f (W y)-y) := by ring
  exact (congrArg norm ha).le.trans ((norm_add_le _ _).trans (add_le_add hr hs))

end LeanLibrary.SeamTime
