module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Finite

/-! ReturnUniformization — Univalent. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnUniformization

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

theorem injective (H : Profile d u θ k t h F) (hk : 0 < k)
    (hw : w ∈ half) (hr : ready t k (F w)) : InjOn F half := by
  intro x hx y hy he
  let R := max (max ‖x‖ ‖y‖) 2 + 1
  let D := half ∩ ball (0:ℂ) R
  have hh : ∀ᶠ i in atTop, InjOn (frame d u θ k i) D := by
    filter_upwards [(grows H.times hk).eventually (eventually_gt_atTop R)] with i hi
    exact (finite_inj (H.unit i) (pos_factor (d i) k) _).mono
      (inter_subset_inter_right half (ball_subset_ball hi.le))
  have hs : D ⊆ half := inter_subset_left
  rcases TauCeti.hurwitz_injOn (half_open.inter isOpen_ball)
    (half_convex.inter (convex_ball (0:ℂ) R)).isPreconnected
    (Eventually.of_forall fun i => ((regular (H.unit i)
      (pos_factor (d i) k) _).differentiableOn.mono hs)) (H.limit.mono hs) hh.frequently
    with hi|⟨b,hb⟩
  · have hlt : max ‖x‖ ‖y‖ < R := (le_max_left _ _).trans_lt (lt_add_one _)
    exact hi ⟨hx,mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hlt)⟩
      ⟨hy,mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hlt)⟩ he
  · have hlt : 2 < R := (le_max_right _ _).trans_lt (lt_add_one _)
    have h₁ : (1:ℂ) ∈ D := ⟨by norm_num [half],by rw [mem_ball_zero_iff,norm_one]; linarith⟩
    have h₂ : (2:ℂ) ∈ D := ⟨by norm_num [half],by simpa using hlt⟩
    have h₁' := (H.carries hw hr).2 _ h₁.1
    have h₂' := (H.carries hw hr).2 _ h₂.1
    rw [hb _ h₁,one_re] at h₁'
    rw [hb _ h₂] at h₂'
    norm_num at h₂'
    linarith

end LeanLibrary.ReturnUniformization
