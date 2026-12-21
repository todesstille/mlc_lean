module

public import LeanLibrary.ComplexDynamics.FirstAccess.Landing

/-! FirstAccess — Dyadic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstAccess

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

open LeanLibrary.PhysicalSeams

theorem node_double (hp : p ≠ 0) (n : ℕ) : node (2*p) n = Q (node p n) := by
  obtain ⟨d,u,h⟩ := row_spec p n
  have hp' : 2*p ≠ 0 := mul_ne_zero two_ne_zero hp
  have he : label d (2*p) = fun i => (label d p i)^2 := by
    funext i
    unfold label
    rw [← direction_mul,Int.cast_mul,mul_assoc]
    norm_num
  obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract (θ := label d (2*p)) h.times h.phases
    (fun _ => direction_norm _) h.critical
  have hf := subprofile h hl.tendsto_atTop
  have hc : Canonical (2*p) (n+1) G := ⟨_,_,hG⟩
  have hG' : Profile (d ∘ l) (u ∘ l) (fun i => (label d p (l i))^2) (n+1) (-1) 0 G := by
    rw [he] at hG; exact hG
  have hi := canonical_unique hp' (Nat.succ_pos _) (row_spec (2*p) n) hc
  obtain ⟨_,hF⟩ := (all_zero (by simp) hp (Nat.succ_pos _) h).2.extension
  obtain ⟨_,hh⟩ := (all_zero (by simp) hp' (Nat.succ_pos _) hG).2.extension
  have hq : Continuous Q := by unfold quadraticMap; fun_prop
  have h₁ := (hq.tendsto _).comp ((hF.finite _ zero_edge).comp real_limits)
  have h₂ : Tendsto (fun r : ℝ => 2 * (r:ℂ)) (𝓝[>] 0) (𝓝[half] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using ((tendsto_nhdsWithin_iff.mp real_limits).1.const_mul (2:ℂ))
    exact (tendsto_nhdsWithin_iff.mp real_limits).2.mono fun _ hr => double_half hr
  rw [node,hi.2 zero_edge,node]
  apply tendsto_nhds_unique ((hh.finite _ zero_edge).comp h₂)
  apply h₁.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [comp_apply,ofReal_zero,add_zero] using CuspChart.doubling hf hG' (real_half hr)

theorem tip_double (hp : p ≠ 0) (n : ℕ) : tip (2*p) n = tip p n := by
  have hb : node p n ∈ basin := (node_depth hp n).1 0 (Nat.succ_pos _)
  rw [tip,mark,node_double hp,abel hb,AbelSeam.turn_shift]
  rfl

theorem dyadic_landing (m : ℕ) : Tendsto (tip (2^m)) atTop (𝓝 0) := by
  induction m with
  | zero => simpa only [pow_zero] using first_landing
  | succ m ih =>
    rw [pow_succ']
    exact ih.congr fun n => (tip_double (pow_ne_zero _ two_ne_zero) n).symm

end LeanLibrary.FirstAccess
