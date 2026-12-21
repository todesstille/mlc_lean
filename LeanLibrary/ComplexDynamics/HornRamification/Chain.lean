module

public import LeanLibrary.ComplexDynamics.HornRamification.Outgoing

/-! HornRamification — Chain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornRamification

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

open LeanLibrary.HornNormalization

open LeanLibrary.AbelSeam

open LeanLibrary.HornContinuation

theorem outgoing_free (ht : t ∈ region) (he : turn (coord (trace t)) ≠ 1) :
    deriv trace t ≠ 0 := by
  intro hd
  obtain ⟨n,_,hn⟩ := (critical_outgoing ht).mp hd
  have hh := coord_eq (repeated_shift (represents (past ht n)) n)
  rw [TransitEnds.iterate,sub_add_cancel,hn,coord_eq origin,zero_add] at hh
  exact he (turn_one_iff.mpr ⟨n,by simpa using hh⟩)

theorem horn_deriv (ht : t ∈ region) : deriv horn t =
    deriv coord (trace t) * deriv trace t := by
  have h := (LavaursAccess.incoming_analytic _ ht).differentiableAt.hasDerivAt.comp t
    (LavaursFibers.first_entire t (mem_univ _)).differentiableAt.hasDerivAt
  exact (h.sub_const 1).deriv

theorem critical_lift (ht : t ∈ region) :
    deriv horn t = 0 ↔
      (∃ n : ℕ, Q^[n] (trace t) = 0) ∨ ∃ n : ℕ, 0 < n ∧ trace (t-n) = 0 := by
  rw [horn_deriv ht,mul_eq_zero,critical_incoming ht,critical_outgoing ht]

theorem turn_horn (t : ℂ) : turn (horn t) = turn (coord (trace t)) := by
  simpa only [horn,sub_add_cancel] using (AbelSeam.turn_shift (horn t)).symm

theorem horn_free (ht : t ∈ region) (he : turn (horn t) ≠ 1) :
    deriv horn t ≠ 0 := by
  rw [turn_horn] at he
  rw [horn_deriv ht]
  exact mul_ne_zero (incoming_free ht he) (outgoing_free ht he)

theorem projected_deriv (ht : t ∈ region) :
    deriv renorm (turn t) * turn t = turn (horn t) * deriv horn t := by
  have hh := (HornContinuation.regular ht).hasDerivAt.comp t (AbelSeam.turn_deriv t)
  have he := (AbelSeam.turn_deriv _).comp t
    (HornNormalization.analytic _ ht).differentiableAt.hasDerivAt
  have heq := hh.unique (he.congr_of_eventuallyEq
    ((region_open.eventually_mem ht).mono fun _ hz => semiconjugacy hz))
  apply mul_left_cancel₀ kappa_size.2.2
  linear_combination heq

theorem critical_projection (ht : t ∈ region) :
    deriv renorm (turn t) = 0 ↔ deriv horn t = 0 := by
  have hh := projected_deriv ht
  have hn : ∀ s, turn s ≠ 0 := fun _ => Complex.exp_ne_zero _
  constructor
  · intro h
    rw [h,zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hn _)
  · intro h
    rw [h,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hn _)

end LeanLibrary.HornRamification
