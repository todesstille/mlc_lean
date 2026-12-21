module

public import LeanLibrary.ComplexDynamics.BasinTransit.Passage

/-! BasinTransit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BasinTransit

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

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

/-- A finite list of successive transits at the same parameter phase.
The last point need not have an incoming coordinate. -/
inductive Visits (t : ℂ) : ℕ → ℂ → Prop where
  | start : Visits t 0 0
  | step {k : ℕ} {w s : ℂ} : Visits t k w → incoming w s → Visits t (k+1) (trace (t+s))

theorem first_visit (t : ℂ) : Visits t 1 (trace t) := by
  simpa only [add_zero] using Visits.step (Visits.start (t := t)) origin

theorem repeated (hu : Tendsto u atTop (𝓝 t)) (h : Visits t k w) :
    Tendsto (fun n => (quadraticMap (sample u n))^[k*(n+1)] 0) atTop (𝓝 w) := by
  induction h with
  | start => simp only [zero_mul,iterate_zero_apply];exact tendsto_const_nhds
  | @step k w s _ hs ih =>
    refine (transit hu ih hs).congr fun n => ?_
    rw [← iterate_add_apply,Nat.succ_mul,add_comm]

/-- Green functions after any fixed number of successive passes.
The last value can be in the escaping set. -/
theorem potential_limit (hu : Tendsto u atTop (𝓝 t)) (h : Visits t k w) :
    Tendsto (fun n => 2^(k*(n+1)) * parameterHeight (sample u n)) atTop
      (𝓝 (2*potential (1/4) w)) := by
  have hh := (continuous_green_pair.continuousAt.tendsto.comp
    ((sample_limit hu).prodMk_nhds (repeated hu h))).const_mul 2
  refine hh.congr fun n => ?_
  change 2*potential (sample u n) ((quadraticMap (sample u n))^[k*(n+1)] 0) = _
  rw [quadratic_height,(critical_height _).1]
  ring

theorem second_scale (hu : Tendsto u atTop (𝓝 t)) (h : incoming (trace t) s) :
    Tendsto (fun n => 4^n * parameterHeight (sample u n)) atTop
      (𝓝 (green (t+s)/2)) := by
  have hh := (potential_limit hu (.step (first_visit t) h)).div_const 4
  rw [show 2*potential (1/4) (trace (t+s))/4 = green (t+s)/2 by
    rw [green,at_cusp];ring] at hh
  refine hh.congr fun n => ?_
  change 2^(2*(n+1)) * parameterHeight (sample u n)/4 = _
  rw [pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ]
  ring

end LeanLibrary.BasinTransit
