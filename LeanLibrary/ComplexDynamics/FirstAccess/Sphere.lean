module

public import LeanLibrary.ComplexDynamics.FirstAccess.Root

/-! FirstAccess — Sphere. -/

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

theorem hit_sphere (hn : 0 < n)
    (hy : r < dist (primaryMultiplier (n+1)/2) x)
    (hi : PeriodicWindow.segment k 1 1 2 (ball x r) n (-1)) :
    ∃ z ∈ sphere x r, dist (pass n (-1) z) x < r := by
  obtain ⟨hc,hl⟩ := primary_ray hn
  let a := 1 / factor n (k+1)
  have ha : 0 < a := one_div_pos.mpr (pos_factor _ _)
  have hs : (2:ℝ)^(n+1)*a = 1 / factor n k := by
    have hh : factor n (k+1) = factor n k * 2^(n+1) := by
      rw [factor,factor,Nat.mul_succ,pow_add]
    unfold a
    rw [hh]
    have := pos_factor n k
    field_simp
  have hp := first_period n
  have h₁ : ∀ t > 0, ContinuousOn (upperRay (plane n (-1)) (label id 1 n)) (Ici t) :=
    fun t ht => upper_tail_continuous hp.1 (by rwa [hc])
  have h₂ : ∀ t ∈ Icc a (2^(n+1)*a),
      dist (upperRay (plane n (-1)) (label id 1 n) t) x < r := by
    intro t ht
    have h₁' := (div_le_iff₀ (pos_factor n (k+1))).mp ht.1
    have h₂' := ht.2
    rw [hs] at h₂'
    have h₃ := (le_div_iff₀ (pos_factor n k)).mp h₂'
    exact mem_ball.mp (hi t (by rwa [mul_comm]) (by rw [mul_comm]; linarith)).2
  obtain ⟨t,ht,he,hu⟩ := crossing
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (Nat.succ_ne_zero n)) ha h₁ hl hy h₂
  refine ⟨_,mem_sphere.mpr he,?_⟩
  rw [pass,upper_iterate hp.1 (by rwa [hc]),hp.2]
  exact hu

theorem sphere_out (hs : sphere x r ⊆ basin) (he : ∀ z ∈ sphere x r, r < dist (lavaurs (-1) z) x) :
    ∀ᶠ n in atTop, ∀ z ∈ sphere x r, r < dist (pass n (-1) z) x := by
  by_contra hb
  obtain ⟨d,hd,hn⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  push Not at hn
  choose z hz hh using hn
  obtain ⟨w,hw,l,hl,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hz
  have ha := (transit_joint (hs hw) (-1)).comp
      ((hd.tendsto_atTop.comp hl.tendsto_atTop).prodMk (tendsto_const_nhds.prodMk_nhds ht))
  have hb' := ha.dist (tendsto_const_nhds (x := x))
  simp only [comp_apply] at hb'
  have he' (i : ℕ) := hh (l i)
  unfold pass at he'
  exact (he w hw).not_ge (le_of_tendsto hb' (Eventually.of_forall he'))

end LeanLibrary.FirstAccess
