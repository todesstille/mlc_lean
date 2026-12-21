module

public import LeanLibrary.ComplexDynamics.LavaursBoundary.Finite

/-! LavaursBoundary — Infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursBoundary

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

theorem compare (hs : Sheet t k F) {y : ℝ} (hr : |y| < r) :
    dist (F (xy r y)) (F (r:ℂ)) ≤ 2*4/r * |y| := by
  have hd : dist (xy r y) r = |y| := by simp [dist_eq_norm_sub,xy]
  have hsub : ball (r:ℂ) r ⊆ half := by
    intro w hw
    have hh := Complex.re_le_norm ((r:ℂ)-w)
    rw [sub_re,ofReal_re,← dist_eq_norm,dist_comm] at hh
    show 0 < w.re
    linarith [mem_ball.mp hw]
  rw [← hd]
  obtain ⟨_,hl⟩ := hs.label
  refine LeanLibrary.RadialOscillation.local_oscillation
    (hl.analytic.differentiableOn.mono hsub) ?_ ((abs_nonneg _).trans_lt hr)
    (mem_ball.mpr (hd.trans_lt hr))
  exact fun _ hw => mem_ball_zero_iff.mpr (short (stays_filled (hs.inside (hsub hw))))

theorem at_height (hs : Sheet t k F) (y : ℝ)
    (hx : Tendsto (fun r : ℝ => F (r:ℂ)) atTop (𝓝 x)) :
    Tendsto (fun r => F (xy r y)) atTop (𝓝 x) := by
  refine hx.congr_dist (squeeze_zero' (g := fun r => 2*4/r * |y|) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_)
  · filter_upwards [eventually_gt_atTop |y|] with r hr
    rw [dist_comm]; exact compare hs hr
  · have hh := (tendsto_const_nhds (x := (2*4:ℝ))).div_atTop (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
    simpa using hh.mul_const |y|

theorem far (H : Profile d u θ k t 0 F) (hs : Sheet t k F)
    (hx : Tendsto (fun r : ℝ => F (r:ℂ)) atTop (𝓝 x)) (ha : 0 < a) :
    ∃ B, 0 < B ∧ ∀ z ∈ half, B < ‖z‖ → dist (F z) x < a := by
  obtain ⟨B,hB,h⟩ := span H hs (half_pos ha)
  refine ⟨2*B,by linarith,fun z hz h' => ?_⟩
  have hu := norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (show 0 < z.re from hz)] at hu
  obtain ⟨r,hr,hx'⟩ := ((eventually_gt_atTop B).and
    (Metric.tendsto_nhds.mp (at_height hs z.im hx) _ (half_pos ha))).exists
  have hv := h z.re r z.im hz (by linarith) (Or.inr (by
    rcases lt_or_ge B z.re with hh|hh
    · exact Or.inl ⟨hh,hr⟩
    exact Or.inr (by linarith)))
  rw [show xy z.re z.im = z from re_add_im z] at hv
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv hx').trans_eq (add_halves a))

end LeanLibrary.LavaursBoundary
