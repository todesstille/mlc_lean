module

public import LeanLibrary.ComplexDynamics.HornNormalization.Upper
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornNormalization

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


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

open LeanLibrary.MirrorLine

theorem reflect (t : ℂ) : trace (mirror t) = conj (trace t) := by
  simp only [trace,MirrorLine.target,canonical,MirrorLine.symmetry (Ultrafilter.of_le atTop)]
  simp [map_ofNat]

theorem reflect_at_end (ht : t.im < -2*Real.pi) : horn (mirror t) = conj (horn t) := by
  have hh : 0 < (mirror t).im := by simp [mirror,kappa]; linarith
  have hp := later_gap _ (domain (Or.inl hh))
  have hq := continuous_conj.continuousAt.tendsto.comp (later_gap t (domain (Or.inr ht)))
  unfold horn
  rw [map_sub,map_one]
  congr 1
  apply tendsto_nhds_unique hp
  refine hq.congr (fun n => ?_)
  dsimp only [comp_apply]
  rw [show mirror t + n = mirror (t+n) by simp [mirror]; ring,
    position_formula,position_formula,reflect]
  simp [map_ofNat]

theorem lower_end :
    Tendsto (fun z : ℂ => horn z - z) (comap Complex.im atBot) (𝓝 kappa) := by
  have he : Tendsto mirror (comap Complex.im atBot) (comap Complex.im atTop) := by
    refine tendsto_comap_iff.mpr (tendsto_atTop.mpr fun b => ?_)
    filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-b-2*Real.pi))] with z hz
    simp [mirror,kappa]
    linarith
  have hh := (continuous_conj.continuousAt.tendsto.comp (upper_end.comp he)).add_const kappa
  rw [map_zero, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (-2*Real.pi))] with z hz
  simp only [comp_apply,reflect_at_end hz]
  simp [mirror]
  ring

def region := trace ⁻¹' basin

theorem region_open : IsOpen region := basin_open.preimage continuous_trace

theorem analytic : AnalyticOnNhd ℂ horn region := by
  exact (LavaursAccess.incoming_analytic.comp (LavaursFibers.first_entire.mono
    (subset_univ region)) (fun _ hx => hx)).sub analyticOnNhd_const

theorem shift (ht : t ∈ region) : horn (t+1) = horn t + 1 := by
  rw [horn,horn,trace_step,at_cusp,JointTransit.abel ht]
  ring

/-- Kapiamba (v1), Proposition 4.1, with explicit lower constant. -/
theorem ends :
    (∀ z : ℂ, 0 < z.im ∨ z.im < -2*Real.pi → z ∈ region) ∧
    Tendsto (fun z : ℂ => horn z - z) (comap Complex.im atTop) (𝓝 0) ∧
    Tendsto (fun z : ℂ => horn z - z) (comap Complex.im atBot) (𝓝 kappa) :=
  ⟨fun _ h => domain h,upper_end,lower_end⟩

end LeanLibrary.HornNormalization
