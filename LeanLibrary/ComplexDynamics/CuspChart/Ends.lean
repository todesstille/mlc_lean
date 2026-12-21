module

public import LeanLibrary.ComplexDynamics.CuspChart.Edge

/-! CuspChart — Ends. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspChart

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

theorem real_infinity (hE : Extension F x) : Tendsto (fun r : ℝ => F (r:ℂ)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  obtain ⟨B,hB,h⟩ := hE.far a ha
  filter_upwards [eventually_gt_atTop B] with r hr
  have hw : (r:ℂ) ∈ half := by simpa [half] using hB.trans hr
  have he := h r (included hw) (by rwa [norm_real,Real.norm_eq_abs,abs_of_pos (hB.trans hr)])
  rwa [hE.same hw] at he

theorem Primary.ends (H : Primary d u t F) :
    Extension F (1/2) ∧ extendFrom half F 0 = 1/2 := by
  obtain ⟨x,hE⟩ := extend_chart H H.sheet
  have hx := real_infinity hE
  have hz : Tendsto (fun r : ℝ => 2*r) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    simp only [id_eq]; linarith
  have h₀ : Q x = x := by
    refine tendsto_nhds_unique ((hx.pow 2).add_const ((1:ℂ)/4)) ((hx.comp hz).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    simp only [comp_apply,ofReal_mul,ofReal_ofNat]
    exact (H.doubles (show (r:ℂ) ∈ half by simpa [half] using hr)).symm
  have hf := H.doubles_edge hE (show (0:ℂ) ∈ edge by simp [edge])
  rw [mul_zero] at hf
  exact ⟨fixed_cusp h₀ ▸ hE,fixed_cusp hf⟩

end LeanLibrary.CuspChart
