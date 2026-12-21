module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Result
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Upper and lower end normalization of the horn map (Kapiamba v1, Proposition 4.1). -/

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

/-- Reciprocal orbit in the outgoing coordinate. -/
def position (s : ℂ) := recPos (trace s) 0

/-- The branch cut points down, so the two ends of the upper transit use one logarithm. -/
def timer (z : ℂ) := z - Complex.log (z * -I)

theorem position_formula (s : ℂ) : position s = -(trace s - 1/2)⁻¹ := rfl

theorem earlier (t : ℂ) (m : ℕ) : position (t-m) = raw ω m t := by
  have hc : ∀ n : ℕ, ∀ z : ℂ, clock ω n z = canonical (z-n) := by
    intro n
    induction n with
    | zero => intro z; simp [canonical]
    | succ k ih =>
      intro z
      have hh := TransitTranslation.translate (Ultrafilter.of_le _) (z-1) k
      simp only [sub_add_cancel] at hh
      rw [hh, ih, Nat.cast_succ, show z - 1 - k = z - (k + 1) by ring]
  rw [position_formula,trace,MirrorLine.target,raw,CriticalShot.reciprocal,quadratic_coeff,hc,
    add_sub_cancel_left]

theorem later (t : ℂ) (m : ℕ) : position (t+m) = recPos (trace t) m := by
  rw [position_formula,← TransitEnds.iterate]; rfl

theorem earlier_gap (t : ℂ) :
    Tendsto (fun m : ℕ => position (t-m) + ((out m:ℂ)⁻¹)) atTop (𝓝 (t-base)) := by
  simpa only [earlier,real_raw (Ultrafilter.of_le atTop),ofReal_inv,sub_neg_eq_add,out]
    using TransitTranslation.difference (Ultrafilter.of_le atTop) t base

theorem later_gap (t : ℂ) (ht : trace t ∈ basin) :
    Tendsto (fun m : ℕ => position (t+m) + ((entry m:ℂ)⁻¹)) atTop (𝓝 (coord (trace t))) := by
  have he (m : ℕ) : position (t+m) + ((entry m:ℂ)⁻¹) = IncomingBasin.gap (trace t) m := by
    rw [later,IncomingBasin.gap,recPos,recPos,critical,sub_neg_eq_add]
  simp_rw [he]
  exact IncomingCompactness.converges ht

end LeanLibrary.HornNormalization
