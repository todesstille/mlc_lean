module

public import LeanLibrary.ComplexDynamics.SmallAngularAccess.Angle

/-! SmallAngularAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SmallAngularAccess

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

theorem free_half (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hl : Tendsto (fun i => (2:ℝ)^(d i+1) * ρ i) atTop atTop) :
    ∀ᶠ i in atTop, potential (plane (d i) (u i)) 0 < ρ i/2 := by
  obtain ⟨j,hj⟩ := cutoff (‖t‖+1)
  have he := hl.atTop_div_const (by norm_num : (0:ℝ) < 2)
  simp only [mul_div_assoc] at he
  filter_upwards [hd.eventually hj,above hd he j,hu.eventually
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖t‖)))] with i hi h hu'
  exact (hi _ hu').trans_le h

/-- At intermediate heights a half-turn, even perturbed by o(height),
cannot lead to the positive cusp. -/
theorem no_half_turn (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (ha : Tendsto ρ atTop (𝓝 0))
    (hl : Tendsto (fun i => (2:ℝ)^(d i+1) * ρ i) atTop atTop)
    (ht : Tendsto (fun i => α i / ρ i) atTop (𝓝 0))
    (hw : Tendsto (fun i => upperRay (plane (d i) (u i)) (-direction (α i)) (ρ i))
      atTop (𝓝 (1/2))) : False := by
  have hg := free_half hd hu hl
  have hp : ∀ᶠ i in atTop, 0 < ρ i := by
    filter_upwards [hg] with i hi
    have hh : 0 ≤ potential (plane (d i) (u i)) 0 := Polynomial.dynamicalGreen_nonneg (by simp) _
    linarith
  have hh : Tendsto (fun i => upperRay (plane (d i) (u i)) (direction (α i)) (ρ i))
      atTop (𝓝 (-(1/2:ℂ))) := by
    refine hw.neg.congr' ?_
    filter_upwards [hg,hp] with i hi h
    rw [flip_ray (direction_norm _) (hi.trans (half_lt_self h)),neg_neg]
  have hs := ht.abs.mul_const (2*Real.pi)
  have hb := ht.abs.const_mul (16 * Real.exp 2 * (2*Real.pi))
  rw [abs_zero,zero_mul] at hs
  rw [abs_zero,mul_zero] at hb
  apply excluded hd hu ha hl
  rw [tendsto_iff_dist_tendsto_zero] at hh ⊢
  have he := hb.add hh
  rw [zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hg,hp,ha.eventually (gt_mem_nhds one_pos),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi h hh' hu'
  have hu'' : |α i| * (2*Real.pi) < ρ i / 2 := by
    rw [abs_div,abs_of_pos h,div_mul_eq_mul_div] at hu'
    linarith [(div_lt_iff₀ h).mp hu']
  exact (dist_triangle_left _ _ _).trans (add_le_add_left (angular_bound h hh'.le hi hu'') _)

end LeanLibrary.SmallAngularAccess
