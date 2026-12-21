module

public import LeanLibrary.ComplexDynamics.WindowStability.Limits

/-! WindowStability — Schwarz. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowStability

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

open LeanLibrary.MarkedProjection

variable {U : Set ℂ} {ε δ : ℝ} {D' : ℕ → Set ℂ}

theorem difference (hr : 0 < r) (he : 0 < ε)
    (hd : DifferentiableOn ℂ F (Metric.thickening r D))
    (hf : ∀ z ∈ Metric.thickening r D, ‖F z‖ ≤ ε) (hx : x ∈ D) (hy : y ∈ D) :
    dist (F x) (F y) ≤ (2*ε/r) * dist x y := by
  have hh (w : ℂ) (hw : w ∈ Metric.thickening r D) : dist (F w) (F y) ≤ 2*ε := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (F w) (F y),hf w hw,hf y (Metric.self_subset_thickening hr _ hy)]
  by_cases ht : dist x y < r
  · have hs : ball y r ⊆ Metric.thickening r D := fun _ hz => buffer.expands hy hz
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hs)
      (fun z hz => mem_closedBall.mpr (hh z (hs hz))) ht
  · exact (hh x (Metric.self_subset_thickening hr _ hx)).trans
      ((div_mul_cancel₀ _ hr.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (le_of_not_gt ht) (by positivity)))

theorem stability (hr : 0 < r) :
    ∃ b > (0:ℝ), ∃ ε > (0:ℝ), ∀ D, buffer r D →
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.thickening r D) →
      (∀ w ∈ Metric.thickening r D, dist (F w) (mark w) ≤ ε) →
      ∀ x ∈ D, ∀ y ∈ D, b * dist x y ≤ dist (F x) (F y) := by
  obtain ⟨b,hb,hb'⟩ := lower_rate hr
  refine ⟨b/2,half_pos hb,b*r/4,by positivity,?_⟩
  intro D hh F hd he x hx y hy
  have hf := hd.sub (analytic_mark.differentiableOn.mono hh.1)
  have ht := difference hr (show 0 < b*r/4 by positivity) hf
    (fun z hz => by rw [Pi.sub_apply,← dist_eq_norm]; exact he z hz) hx hy
  rw [show 2*(b*r/4)/r = b/2 by field_simp; ring] at ht
  simp only [dist_eq_norm,Pi.sub_apply] at ht
  rw [show F x - mark x - (F y - mark y) = (F x-F y) - (mark x-mark y) by ring] at ht
  have hg := norm_sub_norm_le (mark x-mark y) (F x-F y)
  rw [norm_sub_rev (mark x-mark y) (F x-F y)] at hg
  have hh' := hb' _ hh x hx y hy
  simp only [dist_eq_norm] at hh' ⊢
  linarith

end LeanLibrary.WindowStability
