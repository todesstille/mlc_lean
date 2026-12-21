module

public import LeanLibrary.ComplexDynamics.ExitPhase.Shift

/-! ExitPhase — Low. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitPhase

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

open LeanLibrary.JointTransit

open LeanLibrary.LavaursCapture LeanLibrary.ClosedWake LeanLibrary.UnitFractionOrbit
open LeanLibrary.PeriodicEdges LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.RayWindow LeanLibrary.LeftRay LeanLibrary.DyadicOrientation

variable {p : ℕ → ℕ}

theorem low (hp : Tendsto p atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hh : ∀ n, parameterHeight (plane (p n) (u n)) ∈ Ioo (0:ℝ) (ε/4^(p n))) :
    green t = 0 ∧ trace t ∈ (quadraticPoly (1/4)).filledJuliaSet ∧
      (t ∈ domain 2 → potential (1/4) (visit 2 t) ≤ 2*ε) := by
  have ha (n : ℕ) : 4^(p n) * parameterHeight (plane (p n) (u n)) < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (hh n).2
  have h0 : Tendsto (fun n => scaled (p n) (u n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := ε) |>.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hp))
      (Eventually.of_forall fun n => (mul_pos (by positivity) (hh n).1).le) ?_
    refine Eventually.of_forall fun n => ?_
    change 2^(p n) * parameterHeight _ ≤ ε/2^(p n)
    rw [le_div_iff₀ (by positivity),mul_right_comm,← mul_pow]
    norm_num
    exact (ha n).le
  refine ⟨tendsto_nhds_unique (moving_green hp hu) h0,(zero_limit hp hu h0).1,fun ht => ?_⟩
  have hv := JointTransit.joint (f := fun m z => (2:ℝ)^(2*(m+1))*parameterHeight (plane m z))
    (p := t) (q := 2*potential (1/4) (visit 2 t))
    (fun _ hw => BasinTransit.potential_limit hw (JointTransit.tracked ht))
  have hb : 2*potential (1/4) (visit 2 t) ≤ 4*ε := by
    refine le_of_tendsto (hv.comp (hp.prodMk hu)) (Eventually.of_forall fun n => ?_)
    change (2:ℝ)^(2*(p n+1))*parameterHeight (plane (p n) (u n)) ≤ 4*ε
    rw [pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha n).le (by norm_num)
  linarith

end LeanLibrary.ExitPhase
