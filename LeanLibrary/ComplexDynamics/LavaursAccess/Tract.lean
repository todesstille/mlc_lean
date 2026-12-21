module

public import LeanLibrary.ComplexDynamics.TransitPullback.Result

/-! Radial limits of consecutive charts stay in the incoming basin. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursAccess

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

open LeanLibrary.TransitPullback

/-- Translating a putative unbounded tract back by a large integer
produces a connected set of small trace diameter meeting a fixed compact. -/
theorem confinement (hy : y ∈ basin) :
    ∃ b > (0:ℝ), ∀ S : Set ℂ, IsPreconnected S →
      (∀ w ∈ S, dist (trace w) y < b) → ∃ C : ℝ, ∀ w ∈ S, ‖w‖ ≤ C := by
  have hn : y ≠ 1/2 := fun h =>
    CuspInterior.not_inside (by rw [interior_basin,← h]; exact hy)
  obtain ⟨B,hB,r,hr,hstrip⟩ := near_regular hn
  obtain ⟨a,ha,hA⟩ := small_image continuous_trace trace_countableFibers
    (isCompact_closedBall (0:ℂ) B) zero_lt_one
  obtain ⟨m,δ,hδ,hd⟩ := uniform_pullback hy ha
  refine ⟨min r δ,lt_min hr hδ,fun S hp hh => ?_⟩
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨0,fun _ hw => False.elim (h ▸ hw : _ ∈ (∅ : Set ℂ))⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (x.re+1)
  let N := n+m
  have hl : x.re+1 < (N:ℝ) := hn.trans_le (by exact_mod_cast Nat.le_add_right n m)
  have he (z : ℂ) (hz : z ∈ S) : z.re < N := by
    by_contra! h
    obtain ⟨v,hv,hv'⟩ := hp.intermediate_value hx hz continuous_re.continuousOn
      (show (N:ℝ) ∈ Icc x.re z.re from ⟨by linarith,h⟩)
    let T := (fun z : ℂ => z-N) '' S
    have ht : IsPreconnected T := hp.image _ (by fun_prop)
    have hm : v-N ∈ T := mem_image_of_mem _ hv
    have hb : v-N ∈ closedBall (0:ℂ) B := by
      apply mem_closedBall_zero_iff.mpr
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simpa [hv'] using (hstrip v (lt_min_iff.mp (hh v hv)).1).2
    have hu := hd N (Nat.le_add_left _ _) _ (ht.image trace continuous_trace.continuousOn)
      (by
        rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
        rw [TransitEnds.iterate,sub_add_cancel]
        exact (lt_min_iff.mp (hh w hw)).2)
    have hd' := hA T _ ht hm hb (fun _ hw => hu _ (mem_image_of_mem _ hm)
      _ (mem_image_of_mem _ hw)) _ (mem_image_of_mem _ hx)
    change dist (x-N) (v-N) < 1 at hd'
    rw [dist_sub_right,dist_comm,dist_eq_norm] at hd'
    have h₀ := (re_le_norm _).trans_lt hd'
    rw [sub_re,hv'] at h₀
    linarith
  refine ⟨N+2*B,fun w hw => (norm_le_abs_re_add_abs_im w).trans ?_⟩
  obtain ⟨h₁,h₂⟩ := hstrip w (lt_min_iff.mp (hh w hw)).1
  have h₃ : |w.re| ≤ N+B := abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) N],by linarith [he w hw]⟩
  linarith

end LeanLibrary.LavaursAccess
