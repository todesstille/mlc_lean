module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Clock

/-! CanonicalRayCharts — Primary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRayCharts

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

theorem right_orbit (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ half) (n : ℕ) :
    0 < (Q^[n] (F w)).re := by
  obtain ⟨hb,he⟩ := MarkedProjection.doubles H hw n
  rw [he]
  exact TransitStrip.right H ht hb

theorem same_right (hx : ∀ n : ℕ, 0 < (Q^[n] x).re) (hy : ∀ n : ℕ, 0 < (Q^[n] y).re)
    (he : Q^[n] x = Q^[n] y) : x = y := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',quadraticMap,quadraticMap] at he
    apply ih
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel he) with h|h
    · exact h
    · have h' := hx n
      rw [h,neg_re] at h'
      linarith [hy n]

theorem primary (H : Primary d u t F) (H' : Primary d' u' t G) (ht : t.im = 0) :
    EqOn F G half := by
  intro w hw
  obtain ⟨m,hm,hm'⟩ := ((IncomingBasin.reaches (H.sheet.inside hw)).and
    (IncomingBasin.reaches (H'.sheet.inside hw))).exists
  have ha : 4 < (recPos (F w) (4+m)).re := by
    have := march hm 4
    norm_num at this
    linarith
  have hb : 4 < (recPos (G w) (4+m)).re := by
    have := march hm' 4
    norm_num at this
    linarith
  apply same_right (n := 4+m) (right_orbit H ht hw) (right_orbit H' ht hw)
  refine late_injective ha hb ?_
  obtain ⟨hc,he⟩ := MarkedProjection.doubles H hw (4+m)
  rw [he,(MarkedProjection.doubles H' hw (4+m)).2]
  exact primary_coordinate H H' hc

theorem depth_one (H : Profile d u (label d p) 1 t 0 F)
    (H' : Profile d' u' (label d' p) 1 t 0 G) (ht : t.im = 0) : EqOn F G half := by
  obtain ⟨_,_,_,hf,he,_⟩ := CuspChart.choice (a := (p:ℝ)) H
  obtain ⟨_,_,_,hg,he',_⟩ := CuspChart.choice (a := (p:ℝ)) H'
  intro w hw
  rw [he w hw,he' w hw]
  exact primary hf hg ht (CuspChart.translated _ hw)

end LeanLibrary.CanonicalRayCharts
