module

public import LeanLibrary.ComplexDynamics.JointTransit.Charts

/-! JointTransit — Holomorphic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JointTransit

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

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

def pass (n : ℕ) (t : ℂ) := (quadraticMap (plane n t))^[n+1]

theorem joint_limit :
    TendstoLocallyUniformlyOn (fun n (x : ℂ × ℂ) => pass n x.1 x.2)
      (fun x => lavaurs x.1 x.2) atTop (univ ×ˢ basin) :=
  local_uniform fun x hx => transit_joint hx.2 x.1

theorem single (t : ℂ) : TendstoLocallyUniformlyOn (fun n => pass n t)
    (lavaurs t) atTop basin := by
  exact joint_limit.comp (fun w : ℂ => (t,w)) (fun w hw => ⟨mem_univ _,hw⟩)
    (continuous_const.prodMk continuous_id).continuousOn

theorem analytic (t : ℂ) : AnalyticOnNhd ℂ (lavaurs t) basin :=
  ((single t).differentiableOn (Eventually.of_forall fun n =>
    ((differentiable_quadraticMap _).iterate (n+1)).differentiableOn)
      basin_open).analyticOnNhd basin_open

theorem derivatives (t : ℂ) : TendstoLocallyUniformlyOn (fun n => deriv (pass n t))
    (deriv (lavaurs t)) atTop basin :=
  (single t).deriv (Eventually.of_forall fun n =>
    ((differentiable_quadraticMap _).iterate (n+1)).differentiableOn) basin_open

theorem commutes (t : ℂ) (hw : w ∈ basin) :
    lavaurs t (quadraticMap (1/4) w) = quadraticMap (1/4) (lavaurs t w) := by
  rw [lavaurs,lavaurs,abel hw,← add_assoc,trace_step,at_cusp]

theorem critical_value (t : ℂ) : lavaurs t 0 = trace t := by
  rw [lavaurs,coord_eq origin,add_zero]

theorem critical_visit (t : ℂ) (k : ℕ) :
    lavaurs t ((quadraticMap (1/4))^[k] 0) = trace (t+k) := by
  rw [lavaurs,coord_eq (repeated_shift origin k),zero_add]

end LeanLibrary.JointTransit
