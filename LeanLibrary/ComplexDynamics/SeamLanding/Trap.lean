module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Result

/-! Boundary exclusion and landing of successive periodic seams. -/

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

theorem match_lift (hp : p ≠ 0) (hf : ContinuousOn f U)
    (hi : ∀ z ∈ U, full (f z) = z)
    (ha : ∀ v, imageLink p n v ∈ U) (hb : f (tip p n) = tip p (n+1)) :
    ∀ v, imageLink p (n+1) v = f (imageLink p n v) := by
  have h := RepellingAccess.unique (n := 1) isPreconnected_univ
    (continuous_link hp (n+1)).continuousOn
    (hf.comp (continuous_link hp n).continuousOn (fun v _ => ha v))
    (fun v _ => by rw [iterate_one,carries_link hp]; exact link_free hp n v)
    (fun v _ => by rw [iterate_one,comp_apply,carries_link hp,hi _ (ha v)])
    (mem_univ (1:J)) (by simp only [comp_apply,tip_one,hb])
  exact fun v => h (mem_univ v)

/-- If a single lifted arc lies in a trapping disk for a chosen inverse,
all later arcs follow this very same branch by connectedness. -/
theorem follow (hp : p ≠ 0) (hf : ContinuousOn f U)
    (hi : ∀ z ∈ U, full (f z) = z) (hu : MapsTo f U U)
    (ha : ∀ v, imageLink p n v ∈ U) (hb : f (tip p n) = tip p (n+1)) :
    ∀ m ≥ n, ∀ v, imageLink p (m+1) v ∈ f '' U := by
  have hh (m : ℕ) (hm : n ≤ m) :
      (∀ v, imageLink p m v ∈ U) ∧ f (tip p m) = tip p (m+1) ∧
        ∀ v, imageLink p (m+1) v = f (imageLink p m v) := by
    induction m, hm using Nat.le_induction with
    | base =>
      exact ⟨ha,hb,match_lift hp hf hi ha hb⟩
    | succ m hm ih =>
      have ha' (v : J) : imageLink p (m+1) v ∈ U := by rw [ih.2.2]; exact hu (ih.1 v)
      have hb' : f (tip p (m+1)) = tip p (m+2) := by
        simpa only [tip_zero] using (ih.2.2 0).symm
      exact ⟨ha',hb',match_lift hp hf hi ha' hb'⟩
  intro m hm v
  exact ⟨_,(hh m hm).1 v,((hh m hm).2.2 v).symm⟩

end LeanLibrary.SeamLanding
