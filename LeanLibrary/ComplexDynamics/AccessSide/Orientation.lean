module

public import LeanLibrary.ComplexDynamics.AccessSide.Clock

/-! AccessSide — Orientation. -/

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

theorem reflection (ha : AnalyticOnNhd ℂ F half) (hr : ∀ a : ℝ, 0 < a → (F a).im = 0)
    (hw : w ∈ half) : conj (F (conj w)) = F w := by
  have hd : DifferentiableOn ℂ (conj ∘ F ∘ conj) half := by
    intro z hz
    have hh := (ha (conj z) (show conj z ∈ half from hz)).differentiableAt.conj_conj
    rw [conj_conj] at hh
    exact hh.differentiableWithinAt
  have he := match_real_axis (hd.analyticOnNhd half_open) ha
    (fun a h => by simp only [comp_apply,conj_ofReal,conj_eq_iff_im,hr a h])
  exact he hw

theorem positive_deriv (ha : AnalyticOnNhd ℂ F half) (he : F 2 = F 1 + 1) :
    ∃ r : ℝ, 0 < r ∧ 0 < (deriv F r).re := by
  have hd (x : ℝ) (hx : 0 < x) := (ha _ (real_half hx)).differentiableAt.hasDerivAt.real_of_complex
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope (fun x => (F (x:ℂ)).re)
    (fun x => (deriv F (x:ℂ)).re) (by norm_num : (1:ℝ) < 2)
    (fun x hx => (hd x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (zero_lt_one.trans hx.1))
  refine ⟨r,zero_lt_one.trans hr.1,?_⟩
  rw [h,ofReal_ofNat,ofReal_one,he,add_re,one_re]
  linarith

theorem above (ha : AnalyticOnNhd ℂ F half) (hr : ∀ a : ℝ, 0 < a → (F a).im = 0)
    (he : F 2 = F 1 + 1) : ∃ z ∈ half, 0 < z.im ∧ 0 < (F z).im := by
  obtain ⟨r,h,hp⟩ := positive_deriv ha he
  let g (z : ℂ) := (r:ℂ) + z * I
  have h0 : g 0 = r := by simp [g]
  have hg : HasDerivAt g I (↑(0:ℝ) : ℂ) := by
    simpa [g] using (((hasDerivAt_id' (0:ℂ)).mul_const I).const_add (r:ℂ))
  have hd : HasDerivAt F (deriv F r) (g (↑(0:ℝ))) := by
    rw [ofReal_zero,h0]
    exact (ha _ (real_half h)).differentiableAt.hasDerivAt
  have ht := (hd.comp _ hg).comp_ofReal.tendsto_slope_zero_right
  have hm : 0 < (deriv F r * I).im := by rwa [mul_I_im]
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((continuous_im.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds hm))).exists
  refine ⟨g s,by simpa [half,g] using h,by simpa [g] using hs,?_⟩
  simp only [comp_apply,zero_add,smul_im,smul_eq_mul,sub_im,ofReal_zero,h0,hr r h,sub_zero] at hs'
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hs'

end LeanLibrary.AccessSide
