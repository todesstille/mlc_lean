module

public import LeanLibrary.ComplexDynamics.PeriodicAnchor.Entry

/-! PeriodicAnchor — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicAnchor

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

/-- Consequence of one convergent backward label for the *physical* rays.
Depth comes first. The truncation constants and both perturbations come last. -/
theorem physical (hp : p ≠ 0) (B : Access) {v : J}
    (ht : Tendsto (fun n => imageLink p n v) atTop (𝓝 0)) {s : ℝ} (hs : B.cut ≤ s) :
    ∀ᶠ n in atTop, ∀ a b, 0 < a → a ≤ 2 → 1 ≤ b →
    ∃ Y V, IsCompact Y ∧ IsCompact V ∧
      pairSet (row p (n+1)) (row p (n+2)) a b ⊆ interior Y ∧ Y ⊆ interior V ∧
      V ⊆ basin ∧ MapsTo mark V (B.lobe s) ∧ InjOn mark V ∧
      (∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V →
        (∀ w ∈ V, dist (f w) (mark w) ≤ ε) →
        InjOn f Y ∧ ∀ x ∈ Y, ∀ y ∈ Y, c * dist x y ≤ dist (f x) (f y)) ∧
      ∃ N : ℕ, ∃ δ > (0:ℝ), ∀ j ≥ N, ∀ u ∈ ball (-1:ℂ) δ,
        PeriodicWindow.segment (n+2) p a b (interior Y) j u := by
  filter_upwards [whole_pair hp B ht s] with n hn a b ha ha' hb
  let D := basin ∩ mark ⁻¹' B.lobe s
  have ho : IsOpen D := analytic_mark.continuousOn.isOpen_inter_preimage
    basin_open (B.open_lobe hs)
  have hk : 2 ≤ n+2 := by omega
  obtain ⟨_,_,_,hS,hU,_⟩ :=
    pair_neighborhood hp hk ha (row_spec p (n+1)) (row_spec p (n+2)) b
  have hi : pairSet (row p (n+1)) (row p (n+2)) a b ⊆ D :=
    subset_inter (hS.trans hU) (hn a b ha)
  obtain ⟨Y,V,hY,hV,hy,hv,hb',hin,hd,hh⟩ :=
    shared_window hp hk ha ha' hb (row_spec p (n+1)) (row_spec p (n+2)) ho hi
  exact ⟨Y,V,hY,hV,hy,hv,hb'.trans inter_subset_right,
    fun _ h => (hb' h).1.2,hin,hd,hh⟩

end LeanLibrary.PeriodicAnchor
