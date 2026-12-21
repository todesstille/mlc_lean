module

public import LeanLibrary.ComplexDynamics.AccessSide.Wall

/-! AccessSide — Result. -/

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

theorem adjacent (p : ℤ) (n : ℕ) : imageLink p (n+1) 1 = imageLink p n 0 := by
  simp only [imageLink,comp_apply,link,arc_zero,arc_one,node]

/-- Every positive integral numerator stays strictly on the upper side of
the separating meridian, at all depths and including all seams. -/
theorem inside_wall (hp : 0 < p) (n : ℕ) (v : J) : ‖imageLink p n v‖ < wall := by
  have hi (m : ℕ) (ha : ‖imageLink p m 1‖ < wall) (u : J) :
      ‖imageLink p m u‖ < wall := by
    by_contra! h'
    obtain ⟨b,_,he⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (1:J)) (mem_univ u) (continuous_link hp.ne' m).norm.continuousOn
      (show wall ∈ Icc _ _ from ⟨ha.le,h'⟩)
    exact no_wall hp.ne' m b he
  induction n generalizing v with
  | zero =>
    apply hi
    rw [imageLink,comp_apply,link,arc_one]
    exact first_node hp
  | succ n ih =>
    apply hi
    rw [adjacent]
    exact ih _

theorem upper_coordinate (hp : 0 < p) (n : ℕ) (v : J) :
    -Real.pi < (coord (link p n v)).im := by
  have hh := inside_wall hp n v
  rw [imageLink,comp_apply,mark,AbelSeam.turn_norm,wall,Real.exp_lt_exp] at hh
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*Real.pi by positivity)
  linarith

end LeanLibrary.AccessSide
