module

public import LeanLibrary.ComplexDynamics.CuspAccess.Access

/-! CuspAccess — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspAccess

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

theorem shifted_segment
    (H : Profile d u (fun i => direction (a * firstAngle (d i+1))) 1 t 0 G)
    (ht : t.im = 0) (ha : a ≠ 0) :
    ∀ r : ℝ, 0 ≤ r → E G (r:ℂ) ∈ basin := by
  obtain ⟨_,F,_,hF,_,hc⟩ := CuspChart.choice H
  intro r hr
  have hw : (r:ℂ) ∈ edge := by simpa [edge] using hr
  rw [hc _ hw]
  apply entire_edge hF ht
  · show 0 ≤ ((r:ℂ) - CuspChart.offset a).re
    rwa [sub_re,offset_re,ofReal_re,sub_zero]
  · have hh : ((r:ℂ) - CuspChart.offset a).im = a*(2*Real.pi) := by
      simp [CuspChart.offset,mul_im,mul_re]
    intro he
    rw [he,zero_im] at hh
    exact (mul_ne_zero ha (by positivity)) hh.symm

theorem protected_segment
    (H : Profile d u (fun i => direction (a * firstAngle (d i+1))) 1 t 0 G)
    (ht : t.im = 0) (ha : a ≠ 0) (B : ℝ) :
    IsCompact ((fun r : ℝ => E G (r:ℂ)) '' Icc 0 B) ∧
    ((fun r : ℝ => E G (r:ℂ)) '' Icc 0 B) ⊆ basin ∧
    (∀ r : ℝ, 0 < r → r ≤ B → G r ∈ (fun r : ℝ => E G (r:ℂ)) '' Icc 0 B) := by
  obtain ⟨_,F,_,hF,_,hc⟩ := CuspChart.choice H
  refine ⟨IsCompact.image_of_continuousOn isCompact_Icc ?_,?_,?_⟩
  · have he : MapsTo (fun r : ℝ => (r:ℂ)-CuspChart.offset a) (Icc 0 B) edge := by
      intro r hr
      show 0 ≤ ((r:ℂ)-CuspChart.offset a).re
      rw [sub_re,ofReal_re,offset_re,sub_zero]
      exact hr.1
    apply (hF.ends.1.regular.comp (show Continuous (fun r : ℝ => (r:ℂ)-CuspChart.offset a)
      by fun_prop).continuousOn he).congr
    exact fun r hr => hc _ (show (r:ℂ) ∈ edge by simpa [edge] using hr.1)
  · rintro _ ⟨r,hr,rfl⟩
    exact shifted_segment H ht ha _ hr.1
  · exact fun r hr h => ⟨r,⟨hr.le,h⟩,extendFrom_extends H.analytic.continuousOn _
      (show (r:ℂ) ∈ half by simpa [half] using hr)⟩

end LeanLibrary.CuspAccess
