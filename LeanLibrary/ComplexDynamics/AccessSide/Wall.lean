module

public import LeanLibrary.ComplexDynamics.AccessSide.Sign

/-! AccessSide — Wall. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AccessSide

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

open LeanLibrary.PeriodicAnchor

theorem node_cusp (hp : p ≠ 0) : lavaurs (-1) (node p 0) = 1/2 := by
  obtain ⟨_,_,h⟩ := row_spec p 0
  exact ChartAttachment.to_cusp (by simp) hp Nat.one_pos h

theorem node_avoids (hp : p ≠ 0) : ‖mark (node p 0)‖ ≠ wall := by
  rw [mark,AbelSeam.turn_norm,wall]
  intro he
  have hh : (-1 + coord (node p 0)).im = -Real.pi := by
    have := Real.exp_injective he
    rw [add_im,neg_im,one_im]
    apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    linarith
  have h := positive_line hh
  have hx : trace (-1 + coord (node p 0)) = 1/2 := node_cusp hp
  rw [green,at_cusp,hx] at h
  have hh' := quadratic_height (1/4) (1/2) 1
  rw [iterate_one,show Q (1/2) = 1/2 by unfold quadraticMap; norm_num,pow_one] at hh'
  linarith

theorem first_node (hp : 0 < p) : ‖mark (node p 0)‖ < wall := by
  obtain ⟨_,_,h⟩ := row_spec p 0
  have hn := node_avoids hp.ne'
  obtain ⟨_,he⟩ := (all_zero (by simp) hp.ne' Nat.one_pos h).2.extension
  have hs : node p 0 ∈ basin := (node_depth hp.ne' 0).1 0 Nat.one_pos
  have hh := ((analytic_mark _ hs).continuousAt.tendsto.comp
    ((he.finite _ zero_edge).comp real_limits)).norm
  exact lt_of_le_of_ne (le_of_tendsto hh (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (first_inward h (by simp) hp hr).le)) hn

theorem no_wall (hp : p ≠ 0) (n : ℕ) (v : J) : ‖imageLink p n v‖ ≠ wall := by
  cases n with
  | zero =>
    by_cases h : v = 1
    · rw [h,imageLink,comp_apply,link,arc_one]
      exact node_avoids hp
    have hz : lavaurs (-1) (link p 0 v) ∈ basin := by
      obtain ⟨_,_,H⟩ := row_spec p 1
      have hh := piece_stop hp (by simp) (Nat.succ_pos 1) H (at_height (row_step hp 0).1 v h)
      exact hh.1 1 (by omega)
    apply wall_free
    apply valid
    rw [imageLink,comp_apply,projected_step hz]
    exact exp_ne_zero _
  | succ n =>
    apply wall_free
    apply valid
    rw [carries_link hp n v]
    exact exp_ne_zero _

end LeanLibrary.AccessSide
