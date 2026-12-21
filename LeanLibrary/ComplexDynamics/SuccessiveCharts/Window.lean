module

public import LeanLibrary.ComplexDynamics.SuccessiveCharts.Interval

/-! SuccessiveCharts — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SuccessiveCharts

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

theorem upper_join (d : ℕ → ℕ) (u : ℕ → ℂ) (k : ℕ) (he : ‖θ n‖ = 1) (s : J) :
    height (d n) (u n) k (join d u θ k n s) ≤ height (d n) (u n) k 0 + 1 := by
  rw [scaled_join he]
  exact add_le_add_right (bounds _ _).2 _

theorem lower_join (d : ℕ → ℕ) (u : ℕ → ℂ) (k : ℕ) (he : ‖θ n‖ = 1) (s : J) :
    height (d n) (u n) (k+1) 0 + 1 ≤ height (d n) (u n) (k+1) (join d u θ k n s) := by
  rw [height_succ,height_succ,scaled_join he,add_mul]
  exact add_le_add_right ((div_le_iff₀ (pos_factor _ _)).mp (bounds _ _).1) _

theorem between (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G) :
    Window d u (join d u θ k) k (k+1) (h+1) 1 := by
  constructor
  · intro a ha
    filter_upwards [(G'.critical.add_const 1).eventually (lt_mem_nhds ha)] with n hn
    exact fun s => (le_of_lt hn).trans (lower_join _ _ _ (H.unit n) s)
  · intro b hb
    have hh := H.critical.add_const 1
    rw [zero_add] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hb)] with n hn
    exact fun s => (upper_join _ _ _ (H.unit n) s).trans (le_of_lt hn)
  · intro C
    filter_upwards [(power_limit H.times).eventually (eventually_ge_atTop C)] with n hn
    intro s
    rw [height_succ]
    have hp : 0 ≤ height (d n) (u n) (k+1) 0 :=
      mul_nonneg (pos_factor _ _).le (Polynomial.dynamicalGreen_nonneg (by simp) _)
    have h₀ := lower_join d u k (H.unit n) s
    exact hn.trans (le_mul_of_one_le_left (pos_factor _ _).le (by linarith))

theorem choose_interval (H : Profile d u θ k t 0 F) :
    ∃ (l : ℕ → ℕ) (S : Set ℂ), Tendsto l atTop atTop ∧
      Limit (join (d ∘ l) (u ∘ l) (θ ∘ l) k) S := by
  obtain ⟨B,hB⟩ := H.critical.bddAbove_range
  have hb (n : ℕ) (s : J) : join d u θ k n s ∈ closedBall (0:ℂ) (4 * Real.exp (B+1)) :=
    mem_closedBall_zero_iff.mpr (BottcherWindow.bound (H.unit n) (time_mem _ _)
      (hB (mem_range_self n)) (by rw [ofReal_re]; exact (bounds _ _).2))
  obtain ⟨l,S,hl,_,hS⟩ := PathLimits.select (isCompact_closedBall _ _)
    (fun n => continuous_join (H.unit n)) hb
  exact ⟨l,S,hl,hS⟩

end LeanLibrary.SuccessiveCharts
