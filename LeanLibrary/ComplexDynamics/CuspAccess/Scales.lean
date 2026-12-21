module

public import LeanLibrary.ComplexDynamics.CuspAccess.Orbit

/-! CuspAccess — Scales. -/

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

theorem scale_norm (j : ℤ) (z : ℂ) : ‖(2:ℂ)^j*z‖ = (2:ℝ)^j*‖z‖ := by
  rw [norm_mul,norm_zpow]
  norm_num

theorem finite_scales (hw : w ≠ 0) {δ B : ℝ} (hδ : 0 < δ) :
    ∃ T : Set ℤ, T.Finite ∧ ∀ᶠ z in 𝓝 w, ∀ j : ℤ, δ ≤ ‖(2:ℂ)^j*z‖ →
      ‖(2:ℂ)^j*z‖ ≤ B → j ∈ T := by
  have hp := norm_pos_iff.mpr hw
  have he := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨m,hm⟩ := ((he.atTop_mul_const hδ).eventually (eventually_gt_atTop (‖w‖+1))).exists
  obtain ⟨n,hn⟩ := ((he.atTop_mul_const (half_pos hp)).eventually (eventually_gt_atTop B)).exists
  refine ⟨_,Set.finite_Icc (-(m:ℤ)) (n:ℤ),?_⟩
  have ha := continuous_norm.continuousAt (x := w)
  filter_upwards [ha.eventually (gt_mem_nhds (lt_add_one _)),
    ha.eventually (lt_mem_nhds (half_lt_self hp))] with z hu hl
  intro j hj hj'
  rw [scale_norm] at hj hj'
  constructor
  · by_contra! h
    have hh := hj.trans (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le) (norm_nonneg z))
    rw [zpow_neg,zpow_natCast,inv_mul_eq_div] at hh
    have hi := (le_div_iff₀ (by positivity)).mp hh
    exact hm.not_ge ((mul_comm _ _).trans_le (hi.trans (le_of_lt hu)))
  · by_contra! h
    have hh := (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le) (norm_nonneg z)).trans hj'
    rw [zpow_natCast] at hh
    exact hn.not_ge ((mul_le_mul_of_nonneg_left (le_of_lt hl) (by positivity)).trans hh)

theorem compact_region (H : Primary d u t F) :
    ∃ δ > 0, ∃ B, ∀ z ∈ half, 1/24 ≤ dist (F z) (1/2) → δ ≤ ‖z‖ ∧ ‖z‖ ≤ B := by
  obtain ⟨hE,h₀⟩ := H.ends
  have he := hE.finite _ (show (0:ℂ) ∈ edge by simp [edge])
  rw [h₀] at he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp he (1/24) (by norm_num))
  obtain ⟨B,_,hb⟩ := hE.far (1/24) (by norm_num)
  refine ⟨δ,hδ,B,fun z hz h => ⟨le_of_not_gt fun hh => h.not_gt ?_,le_of_not_gt fun hh => ?_⟩⟩
  · exact hd ⟨mem_ball_zero_iff.mpr hh,hz⟩
  · exact h.not_gt ((hE.same hz) ▸ hb z (included hz) hh)

end LeanLibrary.CuspAccess
