module

public import LeanLibrary.ComplexDynamics.PhysicalSeams.Lift

/-! PhysicalSeams — Multiplier. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSeams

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

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor LeanLibrary.AccessSide

open LeanLibrary.ShrinkingAccess LeanLibrary.HornContinuation LeanLibrary.HornCovering

variable {U : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.SeamLanding

theorem lavaurs_analytic (t : ℂ) : AnalyticOnNhd ℂ (lavaurs t) basin := by
  intro z hz
  let f (z : ℂ) := t + coord z
  have ha : AnalyticAt ℂ f z := analyticAt_const.fun_add (incoming_analytic _ hz)
  have he : lavaurs t = trace ∘ f := rfl
  rw [he]
  exact AnalyticAt.comp (f := f) (first_entire _ (mem_univ _)) ha

theorem same_derivative (hx : x ∈ basin) (he : lavaurs (-1) x = x) (hm : mark x ∈ regular_values) :
    deriv (lavaurs (-1)) x = deriv full (mark x) := by
  have hl := lavaurs_analytic (-1) x hx
  have hh : lavaurs (-1) x ∈ basin := he.symm ▸ hx
  have hg : full (mark x) = mark x := by rw [projected_step hh,he]
  have hd := (branch (show full (mark x) ∈ regular_values by rwa [hg])).1
  have h : full ∘ mark =ᶠ[𝓝 x] mark ∘ lavaurs (-1) :=
    (hl.continuousAt.eventually (basin_open.mem_nhds hh)).mono (fun _ hz => projected_step hz)
  have ht := h.deriv_eq
  have ha := analytic_mark _ hx
  rw [deriv_comp _ hd.differentiableAt ha.differentiableAt,
    deriv_comp _ (analytic_mark _ hh).differentiableAt hl.differentiableAt,he,mul_comm] at ht
  have hn : deriv mark x ≠ 0 := by
    have hu := (AbelSeam.turn_deriv _).comp x (incoming_analytic _ hx).differentiableAt.hasDerivAt
    change deriv (turn ∘ coord) x ≠ 0
    rw [hu.deriv]
    exact mul_ne_zero (mul_ne_zero kappa_size.2.2 (exp_ne_zero _)) (incoming_free hx hm.2)
  exact (mul_left_cancel₀ hn ht).symm

theorem physical_repeller (hp : 0 < p) (ht : Tendsto (tip p) atTop (𝓝 c)) (hc : c ≠ 0) :
    ∃ x ∈ basin, lavaurs (-1) x = x ∧ 1 < ‖deriv (lavaurs (-1)) x‖ ∧
      TendstoUniformlyOn (link p) (fun _ => x) atTop univ := by
  obtain ⟨x,hx,he,hl⟩ := finite_landing hp ht hc
  have hh := physical_fixed hp.ne' hx hl
  have ha : accumulates p c := ⟨id,tendsto_id,ht⟩
  have hr : c ∈ regular_values := free_after (n := 0) (x := c) post_free
    (fixed_free (fixed hp ha).2.2.2 hc)
  refine ⟨x,hx,hh,?_,hl⟩
  rw [same_derivative hx hh (by rwa [he]),he]
  exact repelling hp ha hc

end LeanLibrary.PhysicalSeams
