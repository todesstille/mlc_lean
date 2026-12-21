module

public import LeanLibrary.ComplexDynamics.HornRamification.Attracting

/-! HornRamification — Incoming. -/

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

theorem phi_step (hw : w ∈ basin) :
    deriv coord w = deriv coord (Q w) * (2*w) := by
  have ha := LavaursAccess.incoming_analytic
  have hh := ((ha _ ((basin_invariant _).mpr hw)).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_quadraticMap _ _))
  apply (((ha _ hw).differentiableAt.hasDerivAt.add_const 1).unique)
  exact hh.congr_of_eventuallyEq ((basin_open.eventually_mem hw).mono fun _ hz =>
    (JointTransit.abel hz).symm)

theorem critical_incoming (hw : w ∈ basin) :
    deriv coord w = 0 ↔ ∃ n : ℕ, Q^[n] w = 0 := by
  constructor
  · intro hn
    by_contra! h
    have hh (n : ℕ) : Q^[n] w ∈ basin ∧ deriv coord (Q^[n] w) = 0 := by
      induction n with
      | zero => exact ⟨hw,hn⟩
      | succ n ih =>
        rw [iterate_succ_apply']
        refine ⟨(basin_invariant _).mpr ih.1,?_⟩
        exact (mul_eq_zero.mp ((phi_step ih.1).symm.trans ih.2)).resolve_right
          (mul_ne_zero two_ne_zero (h n))
    obtain ⟨n,hn⟩ := ((goes_right hw).eventually (eventually_gt_atTop 4)).exists
    exact late_derivative (w := Q^[n] w) hn (hh n).2
  · rintro ⟨n,h⟩
    induction n generalizing w with
    | zero =>
      change w = 0 at h
      rw [phi_step hw,h,mul_zero,mul_zero]
    | succ n ih =>
      rw [iterate_succ_apply] at h
      rw [phi_step hw,ih ((basin_invariant _).mpr hw) h,zero_mul]

theorem incoming_free (hw : w ∈ basin) (he : turn (coord w) ≠ 1) : deriv coord w ≠ 0 := by
  intro hd
  obtain ⟨n,hn⟩ := (critical_incoming hw).mp hd
  have hh := coord_eq (repeated_shift (represents hw) n)
  rw [hn,coord_eq origin] at hh
  exact he (turn_one_iff.mpr ⟨-(n:ℤ),by push_cast; linear_combination -hh⟩)

end LeanLibrary.HornRamification
