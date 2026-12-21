module

public import LeanLibrary.ComplexDynamics.LavaursAccess.Result

/-! Nondegeneracy and marked endpoint transport for periodic labels through all fixed depths. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicCharts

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

/-- The excluded argument accounts for translating the primary
zero-angle profile by the limiting angular displacement. -/
structure Closed (p : ℤ) (t : ℂ) (k : ℕ) (F : ℂ → ℂ) : Prop where
  extension : ∃ x, Extension F x
  domain : ∀ w ∈ edge, w ≠ off p → ready t k (E F w)

theorem extended (H : Profile d u θ k t 0 F) (hk : 0 < k)
    (hi : MapsTo F half (escaping t k)) : ∃ x, Extension F x := by
  obtain ⟨e,_,l,hl,he⟩ := angle_subseq H
  have hw : (1:ℂ) ∈ half := by simp [half]
  exact extend_chart H (LavaursBoundary.sheet (subprofile H hl.tendsto_atTop)
    hk hw (hi hw).1 he)

theorem initial (H : Profile d u (label d p) 1 t 0 F) (ht : t.im = 0) :
    Closed p t 1 F := by
  obtain ⟨_,G,_,hG,_,hc⟩ := CuspChart.choice (a := (p:ℝ)) H
  refine ⟨extended H Nat.one_pos (first_component (a := (p:ℝ)) H).1,
    fun w hw he i hi => ?_⟩
  rw [hc _ hw,show i = 0 by omega,iterate_zero_apply]
  apply entire_edge hG ht _ (sub_ne_zero.mpr he)
  show 0 ≤ (w-off p).re
  rwa [sub_re,offset_re,sub_zero]

theorem real_ne (hp : p ≠ 0) (r : ℝ) : (r:ℂ) ≠ off p := by
  intro he
  have ha := congrArg Complex.im he
  simp [CuspChart.offset,mul_im,mul_re,hp,Real.pi_ne_zero] at ha

theorem Closed.secure (H : Closed p t k F) (hp : p ≠ 0) (hk : 0 < k) :
    SuccessiveCharts.secure F := by
  obtain ⟨_,he⟩ := H.extension
  have hi : MapsTo (fun r : ℝ => (r:ℂ)) (Icc 0 1) edge :=
    fun r hr => by simpa [edge] using hr.1
  refine ⟨_,isCompact_Icc.image_of_continuousOn
    (he.regular.comp continuous_ofReal.continuousOn hi),?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact H.domain _ (hi hr) (real_ne hp r) 0 hk
  · exact fun r hr hr' => ⟨r,⟨hr.le,hr'⟩,he.same (show (r:ℂ) ∈ half by simpa [half] using hr)⟩

end LeanLibrary.PeriodicCharts
