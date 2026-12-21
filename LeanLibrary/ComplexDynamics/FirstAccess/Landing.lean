module

public import LeanLibrary.ComplexDynamics.FirstAccess.Sphere

/-! FirstAccess — Landing. -/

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

/-- The measured physical landing excludes the repelling alternative.
No slit geometry or local connectivity of the horn basin is assumed. -/
theorem first_landing : Tendsto (tip 1) atTop (𝓝 0) := by
  obtain ⟨c,ht,_⟩ := SeamLanding.landing (p := 1) zero_lt_one
  suffices c = 0 by rwa [← this]
  by_contra hc
  obtain ⟨x,hx,he,hd,hw⟩ := PhysicalSeams.capture (p := 1) zero_lt_one ht hc
  obtain ⟨s,hs,hb⟩ := Metric.isOpen_iff.mp basin_open x hx
  obtain ⟨t,ht',he'⟩ := expansion ((JointTransit.analytic (-1) _ hx).differentiableAt) he hd
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht')
  have hs' : r < s := (half_lt_self (lt_min hs ht')).trans_le (min_le_left _ _)
  have ht'' : r < t := (half_lt_self (lt_min hs ht')).trans_le (min_le_right _ _)
  have hfar : r < dist ((1:ℂ)/2) x := by
    by_contra! h
    have hu := hb (mem_ball.mpr (h.trans_lt hs'))
    rw [← interior_basin] at hu
    exact CuspInterior.not_inside hu
  have ha := sphere_out (x := x) (r := r)
    (fun z hz => hb (mem_ball.mpr ((mem_sphere.mp hz).trans_lt hs'))) (by
      intro z hz
      have hh := mem_sphere.mp hz
      exact hh.symm.trans_lt (he' _ (mem_ball.mpr (hh.trans_lt ht''))
        (dist_pos.mp (hh.symm ▸ hr))))
  obtain ⟨k,hk⟩ := (hw (ball x r) isOpen_ball (mem_ball_self hr)).exists
  have hi := (tendsto_id.prodMk (tendsto_const_nhds (x := (-1:ℂ)))).eventually hk
  have hy := (end_limit.dist (tendsto_const_nhds (x := x))).eventually (lt_mem_nhds hfar)
  obtain ⟨n,⟨⟨hn,h₁⟩,h₂⟩,h₃⟩ := ((((eventually_gt_atTop 0).and ha).and hi).and hy).exists
  obtain ⟨z,hz,hz'⟩ := hit_sphere (k := k+2) hn h₃ h₂
  exact hz'.not_ge (h₁ z hz).le

end LeanLibrary.FirstAccess
