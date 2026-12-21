module

public import LeanLibrary.ComplexDynamics.HornNormalization.Calibration
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! HornNormalization — Strip. -/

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

theorem trace_open : IsOpenMap trace := by
  rcases LavaursFibers.first_entire.is_constant_or_isOpenMap with ⟨w,hw⟩|h
  · exact (LavaursFibers.varies ((hw _).trans (hw _).symm)).elim
  · exact h

theorem domain (ht : 0 < t.im ∨ t.im < -2*Real.pi) : trace t ∈ basin := by
  rw [← interior_basin, mem_interior_iff_mem_nhds]
  have h : ∀ᶠ z : ℂ in 𝓝 t, green z = 0 := by
    rcases ht with ha | hb
    · filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds ha)] with z hz
      exact upper_zero (le_of_lt hz)
    · filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hb)] with z hz
      exact lower_zero hz
  refine mem_of_superset (trace_open.image_mem_nhds h) ?_
  rintro _ ⟨z,hz,rfl⟩
  change green z = 0 at hz
  rw [green,at_cusp] at hz
  exact potential_zero.mp hz

theorem away (ht : 0 < t.im) : trace t ≠ 1/2 := by
  have hh := domain (Or.inl ht)
  rw [← interior_basin] at hh
  exact fun he => not_inside (he ▸ hh)

theorem position_large (hR : 0 < R) :
    ∃ B > (0:ℝ), ∀ z : ℂ, B < z.im → R < ‖position z‖ := by
  obtain ⟨B,hb,hs⟩ := strip_control (inv_pos.mpr hR)
  refine ⟨B,hb,fun z hz => ?_⟩
  have he : dist (trace z) (1/2) < R⁻¹ :=
    lt_of_not_ge fun hd => (not_le_of_gt hz) ((le_abs_self _).trans (hs z hd).2)
  rw [position_formula,norm_neg,norm_inv,← dist_eq_norm]
  exact (lt_inv_comm₀ hR (dist_pos.mpr (away (hb.trans hz)))).mpr he

theorem advances (ht : 0 < t.im) : position (t+1) = forward (position t) := by
  have h : centered (trace t) 0 ≠ 0 := sub_ne_zero.mpr (away ht)
  have he : centered (trace t) (0+1) ≠ 0 := by
    rw [centered,TransitEnds.iterate]
    apply sub_ne_zero.mpr
    exact away (by simpa using ht)
  simpa [position,recPos,centered,trace_step,at_cusp,forward] using rec_step h he

theorem positive_start (ht : 0 < t.im) :
    ∀ᶠ m : ℕ in atTop, 0 < (position (t-m)).im := by
  have he : 0 < (t-base).im := by
    rw [base,kappa]
    simp
    linarith [Real.pi_pos]
  have hh := continuous_im.continuousAt.tendsto.comp (earlier_gap t)
  filter_upwards [hh.eventually (lt_mem_nhds he)] with m hm
  simpa [comp_def,← ofReal_inv] using hm

end LeanLibrary.HornNormalization
