module

public import LeanLibrary.ComplexDynamics.SeamLanding.Repelling

/-! SeamLanding — Result. -/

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

theorem attracts_tail (hp : 0 < p) (h : accumulates p c) (hc : c ≠ 0) :
    Tendsto (tip p) atTop (𝓝 c) := by
  obtain ⟨_,_,ha,he⟩ := fixed hp h
  obtain ⟨r,hr,hf⟩ := expansion ha.differentiableAt he (repelling hp h hc)
  obtain ⟨d,hd,ht⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ShrinkingAccess.step hp (half_pos hr))
  obtain ⟨j,hj,hj'⟩ := ((hd.eventually (eventually_ge_atTop N)).and
    (Metric.tendsto_nhds.mp ht _ (lt_min (half_pos hr) hε))).exists
  filter_upwards [eventually_ge_atTop (d j)] with m hm
  suffices hh : dist (tip p m) c < min (r/2) ε from hh.trans_le (min_le_right _ _)
  induction m, hm using Nat.le_induction with
  | base => exact hj'
  | succ m hm ih =>
    have hb : tip p (m+1) ∈ ball c r := mem_ball.mpr (by
      linarith [ih.trans_le (min_le_left _ _),hN m (hj.trans hm),
        dist_triangle (tip p (m+1)) (tip p m) c])
    by_cases hz : tip p (m+1) = c
    · rw [hz,dist_self];exact lt_min (half_pos hr) hε
    have hh := hf _ hb hz
    rw [tip_back hp.ne'] at hh
    exact hh.trans ih

/-- All positive integral labels land in the natural domain. Away from the
puncture the landing point has strictly expanding multiplier. -/
theorem landing (hp : 0 < p) : ∃ c : ℂ, Tendsto (tip p) atTop (𝓝 c) ∧ c ∈ projected ∧
    ‖c‖ < wall ∧ full c = c ∧ (c = 0 ∨ 1 < ‖deriv full c‖) := by
  by_cases hn : ∃ c, accumulates p c ∧ c ≠ 0
  · obtain ⟨c,h,hc⟩ := hn
    obtain ⟨h₁,h₂,_,h₃⟩ := fixed hp h
    exact ⟨c,attracts_tail hp h hc,h₁,h₂,h₃,Or.inr (repelling hp h hc)⟩
  refine ⟨0,?_,Or.inl rfl,by rw [norm_zero];exact zero_lt_one.trans wall_gt,
    full_zero,Or.inl rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hb
  obtain ⟨d,hd,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  obtain ⟨c,l,hl,ht⟩ := tip_select hp d
  refine hn ⟨c,⟨d ∘ l,hd.tendsto_atTop.comp hl.tendsto_atTop,ht⟩,?_⟩
  rintro rfl
  obtain ⟨n,h'⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact h _ h'

end LeanLibrary.SeamLanding
