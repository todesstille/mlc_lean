module

public import LeanLibrary.ComplexDynamics.LavaursCapture.Result

/-! Limiting phases of the central ray exit. -/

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

/-- The parameter chart covers the entire bounded cubic scale. -/
theorem covers (hR : 0 < R) : ∀ᶠ n : ℕ in atTop, ∀ c : ℂ,
    (n:ℝ)^3 * dist c (plane n 0) ≤ R → ∃ t, ‖t‖ ≤ R ∧ plane n t = c := by
  filter_upwards [MeridianArc.scale R,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hs hn
  intro c hc
  by_contra! h
  have hp := dist_pos.mpr (h 0 (by simpa using hR.le))
  have hd : DifferentiableOn ℂ (fun z => (plane n z - c)⁻¹) (closure (ball 0 R)) := by
    rw [closure_ball _ hR.ne']
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    have ha : (n:ℂ)-z ≠ 0 := sub_ne_zero.mpr fun he => by
      rw [← he,norm_natCast] at hz'
      exact hn.not_ge hz'
    have hb : DifferentiableAt ℂ (plane n) z := by
      unfold plane param CardioidPortrait.cardioidParam turn angle
      fun_prop (disch := assumption)
    exact ((hb.sub_const _).inv (sub_ne_zero.mpr (h _ hz'))).differentiableWithinAt
  have hh : ∀ z ∈ frontier (ball (0:ℂ) R),
      ‖(plane n z - c)⁻¹‖ ≤ (2 * dist (plane n 0) c)⁻¹ := by
    intro z hz
    rw [frontier_ball _ hR.ne',mem_sphere,dist_zero_right] at hz
    have he := (hs z 0 hz.le (by simpa using hR.le)).1
    rw [dist_zero_right,hz] at he
    rw [norm_inv,← dist_eq_norm]
    refine (inv_le_inv₀ (dist_pos.mpr (h z hz.le)) (mul_pos two_pos hp)).mpr ?_
    have ht := mul_le_mul_of_nonneg_left (dist_triangle (plane n z) c (plane n 0))
      (show 0 ≤ (n:ℝ)^3 by positivity)
    rw [dist_comm (plane n 0)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^3 by
      exact pow_pos (hR.trans hn) _)
    linarith
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
    hh (subset_closure (mem_ball_self hR))
  rw [norm_inv,← dist_eq_norm] at he
  exact (inv_lt_inv₀ (by positivity) hp |>.mpr (by linarith)).not_ge he

end LeanLibrary.ExitPhase
