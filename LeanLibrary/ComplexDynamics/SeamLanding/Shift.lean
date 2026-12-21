module

public import LeanLibrary.ComplexDynamics.SeamLanding.Trap

/-! SeamLanding — Shift. -/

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

theorem shifted_branch (hp : 0 < p) (hr : 0 < r)
    (hu : ball c (2*r) ⊆ regular_values) (hn : tip p n ∈ ball c r) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball c r) ∧ f c = tip p (n+1) ∧
      MapsTo f (ball c r) projected ∧ (∀ z ∈ ball c r, ‖f z‖ ≤ wall) ∧
      ∀ z ∈ ball c r, full (f z) = z - c + tip p n := by
  let g (z : ℂ) := z - c + tip p n
  have ha : AnalyticOnNhd ℂ g (ball c r) :=
    fun z _ => (analyticAt_id.fun_sub analyticAt_const).fun_add analyticAt_const
  have hm : MapsTo g (ball c r) regular_values := by
    intro z hz
    apply hu
    have hh : dist (g z) (tip p n) = dist z c := by simp [g,dist_eq_norm]
    exact mem_ball.mpr (by linarith [mem_ball.mp hn,mem_ball.mp hz,dist_triangle (g z) (tip p n) c])
  have he := tip_back hp.ne' n
  have hq : tip p (n+1) ∈ projected := valid (by rw [he]; exact exp_ne_zero _)
  have hc : renorm (tip p (n+1)) = g c := by
    rw [← (agrees hq).self_of_nhds,he]; simp [g]
  obtain ⟨f,hf,hb,hf',hi⟩ := lift_projected isOpen_ball (convex_ball _ _) ha hm
    (mem_ball_self hr) hq hc
  have ht : MapsTo f (ball c r) projected := fun _ h => Or.inr (hf' h)
  have hw := bounded_branch isPreconnected_ball hf.continuousOn (mem_ball_self hr)
    (by rw [hb]; exact tip_inside hp _) ht
  exact ⟨f,hf,hb,ht,fun z hz => (hw _ hz).le,fun z hz =>
    (agrees (ht hz)).self_of_nhds.trans (hi z hz)⟩

theorem traps (hp : p ≠ 0) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun n => tip p (d n)) atTop (𝓝 c)) (hU : IsCompact U)
    (hf : ContinuousOn f U) (hi : ∀ z ∈ U, full (f z) = z)
    (hv : MapsTo f U projected) (hu : MapsTo f U U)
    (ha : ∀ v, imageLink p n v ∈ U) (hb : f (tip p n) = tip p (n+1)) : c ∈ projected := by
  have hh := follow hp hf hi hu ha hb
  have hc := (hU.image_of_continuousOn hf).isClosed
  have he : c ∈ f '' U := by
    apply hc.mem_of_tendsto ht
    filter_upwards [hd.eventually (eventually_ge_atTop (n+1))] with i h
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show d i ≠ 0 by omega)
    rw [hj,← tip_one]
    exact hh j (by omega) 1
  exact hv.image_subset he

end LeanLibrary.SeamLanding
