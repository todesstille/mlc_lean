module

public import LeanLibrary.ComplexDynamics.AccessSide.Orientation

/-! AccessSide — Sign. -/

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

theorem upper_sign (ha : AnalyticOnNhd ℂ F half) (hi : InjOn F half)
    (hr : ∀ a : ℝ, 0 < a → (F a).im = 0) (he : F 2 = F 1 + 1)
    (hw : w ∈ half) (hp : 0 < w.im) : 0 < (F w).im := by
  obtain ⟨z,hz,hz',hf⟩ := above ha hr he
  let U := half ∩ {z : ℂ | 0 < z.im}
  have hc : IsPreconnected U := (half_convex.inter (convex_halfSpace_im_gt _)).isPreconnected
  by_contra! h
  obtain ⟨x,hx,h0⟩ := hc.intermediate_value (show w ∈ U from ⟨hw,hp⟩) (show z ∈ U from ⟨hz,hz'⟩)
    (continuous_im.comp_continuousOn (ha.continuousOn.mono inter_subset_left))
    (show (0:ℝ) ∈ Icc (F w).im (F z).im from ⟨h,hf.le⟩)
  have heq : F (conj x) = F x := by
    have hh := congrArg (⇑(starRingEnd ℂ)) (reflection ha hr hx.1)
    rwa [conj_conj,conj_eq_iff_im.mpr (show (F x).im = 0 from h0)] at hh
  exact (show 0 < x.im from hx.2).ne' (conj_eq_iff_im.mp (hi (show conj x ∈ half from hx.1) hx.1 heq))

theorem time_upper (H : Primary d u t F) (ht : t.im = 0) (hw : w ∈ half) (hp : 0 < w.im) :
    -Real.pi < (coord (F w)).im := by
  have he := time_step H (show (1:ℂ) ∈ half by simp [half])
  rw [mul_one] at he
  have hh := upper_sign (time_analytic H) (time_injective H ht) (fun _ h => real_time H ht h) he hw hp
  have h : base.im = -Real.pi := by simp [base,kappa,div_ofNat_im]; ring
  rwa [time,sub_im,h,sub_pos] at hh

theorem first_inward (H : Profile d u (label d p) 1 t 0 G)
    (ht : t.im = 0) (hp : 0 < p) (hr : 0 < r) :
    ‖mark (G r)‖ < wall := by
  obtain ⟨_,_,_,hf,he,_⟩ := CuspChart.choice (a := (p:ℝ)) H
  have hu : 0 < ((r:ℂ) - off (p:ℝ)).im := by
    simp [CuspChart.offset]
    positivity
  have hh := time_upper hf ht (CuspChart.translated (p:ℝ) (real_half hr)) hu
  rw [he _ (real_half hr),mark,AbelSeam.turn_norm,wall,Real.exp_lt_exp]
  nlinarith [Real.pi_pos]

end LeanLibrary.AccessSide
