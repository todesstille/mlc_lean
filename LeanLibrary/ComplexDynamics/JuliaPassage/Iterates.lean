module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Crossing

/-! JuliaPassage — Iterates. -/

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

theorem julia_image (hx : x ∈ frontier K) (m : ℕ) :
    (quadraticMap (1/4))^[m] x ∈ frontier K := by
  refine ⟨subset_closure ((filled_iter_iff _ _ m).mpr
    ((filled_compact _).isClosed.closure_subset hx.1)),?_⟩
  intro hi
  apply hx.2
  have hc := (differentiable_quadraticMap (1/4)).continuous.iterate m
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi))
    (fun z hz => (filled_iter_iff _ _ m).mp (interior_subset hz)))

theorem fixed_steps (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (m : ℕ) :
    Tendsto (fun n => (quadraticMap (u n))^[m] (v n)) atTop
      (𝓝 ((quadraticMap x)^[m] y)) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    simp only [iterate_succ_apply',quadraticMap]
    exact (ih.pow 2).add hu

theorem near.map (hp : near P (frontier K)) (hu : Tendsto u atTop (𝓝 (1/4)))
    (m : ℕ) (g : ℕ → J → J) :
    near (fun n t => (quadraticMap (u n))^[m] (P n (g n t))) (frontier K) := by
  intro l hl t
  obtain ⟨k,w,hk,hw,ht⟩ := hp l hl (fun i => g (l i) (t i))
  exact ⟨k,_,hk,julia_image hw m,fixed_steps (hu.comp (hl.comp hk)) ht m⟩

theorem reparametrize {c : ℂ} {F : J → ℂ} (h : oneAngle c F) (g : J → J) :
    oneAngle c (fun s => F (g s)) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,fun s => he (g s)⟩

end LeanLibrary.JuliaPassage
