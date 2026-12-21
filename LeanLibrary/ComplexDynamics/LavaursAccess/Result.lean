module

public import LeanLibrary.ComplexDynamics.LavaursAccess.Abel

/-! LavaursAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursAccess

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

theorem local_compact (hy : y ∈ basin) (t : ℂ) :
    ∃ b > (0:ℝ), ∀ S : Set ℂ, IsPreconnected S → S ⊆ basin →
      (∀ w ∈ S, dist (lavaurs t w) y < b) → closure S ⊆ basin := by
  obtain ⟨b,hb,h⟩ := confinement hy
  refine ⟨b,hb,fun S hp hi he => ?_⟩
  let f (z : ℂ) := t + coord z
  have hc : ContinuousOn f S := continuousOn_const.add (incoming_analytic.continuousOn.mono hi)
  obtain ⟨C,hC⟩ := h _ (hp.image f hc) (by rintro _ ⟨w,hw,rfl⟩;exact he w hw)
  refine IncomingCompactness.compact (a := C+‖t‖) hp hi (fun z hz => ?_)
  rw [← add_sub_cancel_left t (coord z)]
  exact (norm_sub_le _ _).trans (add_le_add_left (hC _ (mem_image_of_mem f hz)) _)

theorem retain {f : ℝ → ℂ} (hy : y ∈ basin) (hc : ContinuousOn f (Ioi 0))
    (hf : MapsTo f (Ioi 0) basin) (hx : Tendsto f (𝓝[>] 0) (𝓝 x))
    (hl : Tendsto (lavaurs t ∘ f) (𝓝[>] 0) (𝓝 y)) : x ∈ basin ∧ lavaurs t x = y := by
  obtain ⟨b,hb,h⟩ := local_compact hy t
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hl b hb)
  have ho : Ioo (0:ℝ) r ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hm := h _ (isPreconnected_Ioo.image f (hc.mono ho)) (hf.mono_left ho).image_subset
    (by
      rintro _ ⟨s,hs,rfl⟩
      exact he ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hs.1];exact hs.2),hs.1⟩)
  have hi := hm (mem_closure_of_tendsto hx
    ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) r from Ioo_mem_nhdsGT hr).mono
      fun _ hs => mem_image_of_mem f hs))
  exact ⟨hi,tendsto_nhds_unique (((JointTransit.analytic t) x hi).continuousAt.tendsto.comp hx) hl⟩

end LeanLibrary.LavaursAccess
