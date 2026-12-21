module

public import LeanLibrary.ComplexDynamics.TransitPullback.Small

/-! TransitPullback — Free. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitPullback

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

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

theorem late_free (hy : y ∈ basin) :
    ∃ (m : ℕ) (b R : ℝ), 0 < b ∧ 0 < R ∧
      ∀ z, dist (Q^[m] z) y < b → z ∈ K ∧ freeDisk (1/4) z R ∧ ball z R ⊆ K := by
  have hn : y ≠ 1/2 := fun h =>
    CuspInterior.not_inside (by rw [interior_basin,← h]; exact hy)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (basin_open.mem_nhds hy) (isOpen_ne.mem_nhds hn))
  have h₀ : (0:ℂ) ∈ basin := ⟨0,by norm_num [critical_base]⟩
  have he : Tendsto (fun n => Q^[n] 0) atTop (𝓝 (1/2)) := by
    simpa [centered] using (tends_zero h₀).add_const ((1:ℂ)/2)
  have hc : r ≤ dist (1/2) y := le_of_not_gt fun h => (hb (mem_ball.mpr h)).2 rfl
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp he _ (half_pos hr))
  have hq : Continuous Q := by unfold quadraticMap; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 5).uniformContinuousOn_of_continuous
      (hq.iterate m).continuousOn) _ (by linarith : 0 < r/4)
  refine ⟨m,r/4,min δ 1,by linarith,lt_min hδ zero_lt_one,fun z hz => ?_⟩
  have hk : z ∈ K := (filled_iter_iff _ _ _).mp
    (stays_filled (hb (mem_ball.mpr (hz.trans (by linarith)))).1)
  have hw (w : ℂ) (hw : w ∈ ball z (min δ 1)) : dist (Q^[m] w) y < r/2 := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (mem_ball.mp hw)
    have h₃ := short hk
    have hu : w ∈ closedBall (0:ℂ) 5 := by
      rw [mem_closedBall]
      linarith [dist_triangle w z 0,dist_zero_right z]
    have hi := hd w hu z (mem_closedBall_zero_iff.mpr (by linarith)) h₁
    linarith [dist_triangle (Q^[m] w) (Q^[m] z) y]
  refine ⟨hk,fun n h => ?_,fun w h => (filled_iter_iff _ _ _).mp
    (stays_filled (hb (mem_ball.mpr ((hw w h).trans (by linarith)))).1)⟩
  have hg := hw _ h
  have hh := hm (m+n+1) (by omega)
  rw [iterate_succ_apply,iterate_add_apply,quadraticMap_zero_right] at hh
  linarith [dist_triangle_left (1/2) y (Q^[m] (Q^[n] (1/4)))]

end LeanLibrary.TransitPullback
