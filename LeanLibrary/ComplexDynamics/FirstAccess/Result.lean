module

public import LeanLibrary.ComplexDynamics.FirstAccess.Dyadic

/-! FirstAccess — Result. -/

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

theorem full_arcs (m : ℕ) (B : Access) (s : ℝ) :
    ∀ᶠ n in atTop, ∀ v, imageLink (2^m) n v ∈ B.lobe s := by
  apply PeriodicAnchor.whole (pow_ne_zero _ two_ne_zero) B (v := 1) _ s
  simpa only [tip_one] using dyadic_landing m


/-- Both primary labels and all their forward iterates. No convergence
hypothesis on any marked orbit remains. -/
theorem dyadic_window (m : ℕ) (B : Access) {s : ℝ} (hs : B.cut ≤ s) :
    ∀ᶠ n in atTop, ∀ a b, 0 < a → a ≤ 2 → 1 ≤ b →
    ∃ Y V, IsCompact Y ∧ IsCompact V ∧
      pairSet (row (2^m) (n+1)) (row (2^m) (n+2)) a b ⊆ interior Y ∧ Y ⊆ interior V ∧
      V ⊆ basin ∧ MapsTo mark V (B.lobe s) ∧ InjOn mark V ∧
      (∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
        (∀ w ∈ V, dist (f w) (mark w) ≤ ε) →
        InjOn f Y ∧ ∀ x ∈ Y, ∀ y ∈ Y, c * dist x y ≤ dist (f x) (f y)) ∧
      ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ j ≥ N, ∀ u ∈ ball (-1:ℂ) δ,
        PeriodicWindow.segment (n+2) (2^m) a b (interior Y) j u := by
  apply PeriodicAnchor.physical (pow_ne_zero _ two_ne_zero) B (v := 1) _ hs
  simpa only [tip_one] using dyadic_landing m

end LeanLibrary.FirstAccess
