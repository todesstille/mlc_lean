module

public import LeanLibrary.ComplexDynamics.WindowStability.Compact

/-! WindowStability — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowStability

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

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection

variable {U : Set ℂ} {ε δ : ℝ} {D' : ℕ → Set ℂ}

/-- One compact convergence test, chosen before the denominator and phase,
protects a uniform disk neighborhood of each full periodic segment. -/
theorem stable_window (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b) :
    ∃ V, IsCompact V ∧ V ⊆ basin ∧ ∃ R > (0:ℝ), ∃ c > (0:ℝ), ∃ ε > (0:ℝ),
    ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ n ≥ N, ∀ u ∈ ball (-1:ℂ) δ,
    ∃ D, IsOpen D ∧ PeriodicWindow.segment k p a b D n u ∧
      Metric.thickening R D ⊆ V ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F V → (∀ w ∈ V, dist (F w) (mark w) ≤ ε) →
        InjOn F (Metric.thickening R D) ∧
        ∀ x ∈ Metric.thickening R D, ∀ y ∈ Metric.thickening R D,
          c * dist x y ≤ dist (F x) (F y) := by
  obtain ⟨V,hV,hu,R,hR,N,δ,hδ,hh⟩ := compact_test hp hk ha ha' hb
  obtain ⟨c,hc,ε,hε,he⟩ := stability (half_pos hR)
  refine ⟨V,hV,hu,R/2,half_pos hR,c,hc,ε,hε,N,δ,hδ,?_⟩
  intro n hn u h
  obtain ⟨D,ho,hs,hd,hi⟩ := hh _ hn u h
  let W := Metric.thickening (R/2) D
  have hw : Metric.thickening (R/2) W ⊆ Metric.thickening R D :=
    (Metric.thickening_thickening_subset _ _ _).trans (by rw [add_halves])
  have ha := hw.trans hd
  refine ⟨D,ho,hs,(Metric.self_subset_thickening (half_pos hR) W).trans ha,?_⟩
  intro F hf ht
  have h₁ := he W ⟨ha.trans hu,hi.mono hw⟩ F (hf.mono ha) (fun z hz => ht z (ha hz))
  refine ⟨?_,h₁⟩
  intro x hx y hy heq
  have hg := h₁ x hx y hy
  rw [heq,dist_self] at hg
  by_contra hn
  exact (mul_pos hc (dist_pos.mpr hn)).not_ge hg

end LeanLibrary.WindowStability
