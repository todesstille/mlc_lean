module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Tip

/-! JuliaPassage — Sizes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JuliaPassage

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
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u v w : ℕ → ℂ} {x y z : ℂ}
variable {R B : ℝ} {j : ℕ} {S : Set ℂ}

theorem radius (hx : x ∈ frontier K) : 1/2 ≤ ‖x‖ := by
  by_contra! h
  apply hx.2
  rw [interior_basin]
  exact ⟨0,(petal x 0).mpr h⟩

theorem near.bracket (hp : near P (frontier K)) (he : Tendsto d atTop atTop) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ t, ‖upperRay (reference (d n)) 1 (start j (d n))‖ < ‖P n t‖ ∧ ‖P n t‖ < 4 := by
  apply hp.uniform (F := fun n x => ‖upperRay (reference (d n)) 1 (start j (d n))‖ < ‖x‖ ∧ ‖x‖ < 4)
  intro e hd x hx u hu
  have hi : ‖(quadraticMap (1/4))^[j] (1/4)‖ < 1/2 := by
    have hh := (petal 0 (j+1)).mp (by
      linarith [IncomingBasin.standard (j+1),Nat.cast_nonneg (α := ℝ) (j+1)])
    rw [iterate_succ_apply,show quadraticMap (1/4) 0 = 1/4 by simp [quadraticMap]] at hh
    exact hh
  have hb := short ((filled_compact _).isClosed.closure_subset hx.1)
  exact (((real_start_limit j).comp (he.comp hd)).norm.eventually_lt hu.norm
    (hi.trans_le (radius hx))).and (hu.norm.eventually (gt_mem_nhds hb))

theorem small_parameters (R : ℝ) : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖plane n z‖ ≤ 1 := by
  apply on_disk
  intro l hl z _ v hv
  exact ((to_cusp hl hv).norm.eventually
    (gt_mem_nhds (show ‖(1/4:ℂ)‖ < 1 by norm_num [norm_div]))).mono fun _ he => le_of_lt he

def sweep (x : ℂ) (n : ℕ) (s : J) := Path.segment (realPhase n) x s

theorem sweep_bound (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 x)) (hx : ‖x‖ < R) (hb : ‖base‖ < R) :
    ∀ᶠ n in atTop, ∀ s : J, ‖sweep (u n) (d n) s‖ ≤ R := by
  filter_upwards [(phase_limit.comp hd).norm.eventually (gt_mem_nhds hb),
    hu.norm.eventually (gt_mem_nhds hx)] with n hn hm
  intro s
  have hh := (convex_closedBall (0:ℂ) R).segment_subset
    (mem_closedBall_zero_iff.mpr (le_of_lt hn)) (mem_closedBall_zero_iff.mpr (le_of_lt hm))
  rw [← Path.range_segment] at hh
  exact mem_closedBall_zero_iff.mp (hh (mem_range_self s))

theorem cont (hn : R < (j:ℝ)) (hb : ∀ s, ‖sweep x j s‖ ≤ R) :
    Continuous (plane j ∘ sweep x j) := by
  have hc : Continuous (sweep x j) := (Path.segment _ _).continuous
  have ht (s) : (j:ℂ)-sweep x j s ≠ 0 := sub_ne_zero.mpr fun e => by
    have h := hb s
    rw [← e,norm_natCast] at h
    exact hn.not_ge h
  unfold Function.comp plane LiftedFamily.param CardioidPortrait.cardioidParam
    LogarithmicRotation.turn CriticalShot.angle
  fun_prop (disch := apply ht)

end LeanLibrary.JuliaPassage
