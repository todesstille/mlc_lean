module

public import LeanLibrary.ComplexDynamics.SeamLanding.Fixed

/-! SeamLanding — Repelling. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamLanding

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

theorem repelling (hp : 0 < p) (h : accumulates p c) (hc : c ≠ 0) :
    1 < ‖deriv full c‖ := by
  obtain ⟨_,_,ha,he⟩ := fixed hp h
  obtain ⟨r,hr,G,hG,h0,hi,hl⟩ := inverse_sequence hp h hc
  have hh := (hl.deriv (Eventually.of_forall (fun n => (hG n).differentiableOn))
    isOpen_ball).tendsto_at (mem_ball_self hr)
  have hz : Tendsto (fun n => ‖deriv (G n) c‖) atTop (𝓝 0) := by
    simpa using hh.norm
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : HasDerivAt (full^[n+1]) (deriv full c ^ (n+1)) (G n c) := by
    rw [h0]
    exact HasDerivAt.iterate c ha.differentiableAt.hasDerivAt he (n+1)
  have hid : full^[n+1] ∘ G n =ᶠ[𝓝 c] id :=
    (eventually_mem_nhds_iff.mpr (ball_mem_nhds c hr)).mono fun z hz => hi _ _ (mem_of_mem_nhds hz)
  have hk := (hd.comp _ (hG n _ (mem_ball_self hr)).differentiableAt.hasDerivAt).deriv
  rw [hid.deriv_eq,deriv_id] at hk
  have ht := congrArg norm hk
  rw [norm_mul,norm_pow,norm_one] at ht
  by_contra! hle
  have hb := pow_le_one₀ (norm_nonneg _) hle (n := n+1)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _))
    (ht ▸ hn))

theorem expansion (ha : DifferentiableAt ℂ f c) (hf : f c = c) (hd : 1 < ‖deriv f c‖) :
    ∃ r > (0:ℝ), ∀ z ∈ ball c r, z ≠ c → dist z c < dist (f z) c := by
  have ht := ha.hasDerivAt.tendsto_slope.norm.eventually (lt_mem_nhds hd)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  refine ⟨r,hr,fun z hz hne => ?_⟩
  have h : 1 < ‖slope f c z‖ := hh (mem_ball.mp hz) hne
  rw [slope_def_field,hf,norm_div,lt_div_iff₀ (norm_sub_pos_iff.mpr hne),one_mul] at h
  simpa only [dist_eq_norm] using h

end LeanLibrary.SeamLanding
