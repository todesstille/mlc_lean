module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Identification

/-! ReturnUniformization — Period. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnUniformization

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

theorem reaches (he : ‖e‖ = 1) (hh : 0 ≤ h) (hx : h < potential (1/4) x) :
    ∃ z ∈ half, output e h z = x := by
  have hh' : x ∈ aboveCritical (1/4) := (zero_cusp.trans_le hh).trans_lt hx
  obtain ⟨y,hy,rfl⟩ := (high_bijection _).surjOn hh'
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  rw [high_potential (basin_series _) hy,targetHeight,zero_cusp] at hx
  let z := -Complex.log (y/e) - (h:ℂ)
  have he' : (h:ℂ)+z = -Complex.log (y/e) := add_sub_cancel _ _
  refine ⟨z,?_,?_⟩
  · change 0 < (-Complex.log (y/e) - (h:ℂ)).re
    rw [sub_re,neg_re,log_re,norm_div,he,div_one,ofReal_re]
    linarith
  · rw [output,he',chart,input,ofReal_one,div_one,neg_neg,
      Complex.exp_log (div_ne_zero (show y ≠ 0 from hy.2) hn),mul_div_cancel₀ _ hn]

theorem output_shift (he : ‖e‖ = 1) (hh : 0 ≤ h) (hx : x ∈ half) (hy : y ∈ half)
    (heq : output e h x = output e h y) :
    (x-y).re = 0 ∧ ∀ z, output e h (z+(x-y)) = output e h z := by
  have hv (z : ℂ) (hz : z ∈ half) : (h:ℂ)+z ∈ half := by
    change 0 < ((h:ℂ)+z).re
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos hh hz
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have ha := (high_bijection _).injOn (punctured he one_pos (hv x hx))
    (punctured he one_pos (hv y hy)) heq
  unfold input at ha
  simp only [ofReal_one,div_one] at ha
  have hb := mul_left_cancel₀ hn ha
  have hp : Complex.exp (-(x-y)) = 1 := by
    rw [show -(x-y) = -((h:ℂ)+x)- -((h:ℂ)+y) by ring,Complex.exp_sub,hb,
      div_self (Complex.exp_ne_zero _)]
  constructor
  · have hc := congrArg norm hp
    rw [Complex.norm_exp,norm_one,Real.exp_eq_one_iff,neg_re] at hc
    exact neg_eq_zero.mp hc
  · intro z
    simp only [output,chart,input,ofReal_one,div_one,← add_assoc,neg_add,Complex.exp_add,hp,mul_one]

end LeanLibrary.ReturnUniformization
