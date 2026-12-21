module

public import LeanLibrary.ComplexDynamics.FirstExitChart.Result

/-! Univalence of non-degenerate imploded charts at positive depth. -/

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

theorem finite_inj (he : ‖e‖ = 1) (hb : 0 < b) (c : ℂ) :
    InjOn (chart c e b) (half ∩ ball 0 b) := by
  have ha (z : ℂ) (hz : z ∈ ball (0:ℂ) b) : |(-(z / (b:ℂ))).im| < Real.pi := by
    rw [neg_im,abs_neg,div_ofReal_im,abs_div,abs_of_pos hb]
    exact (div_lt_one hb |>.mpr ((abs_im_le_norm z).trans_lt
      (mem_ball_zero_iff.mp hz))).trans (by linarith [Real.pi_gt_three])
  intro z hz w hw h
  have hh := (high_bijection c).injOn (punctured he hb hz.1) (punctured he hb hw.1) h
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have he' := mul_left_cancel₀ hn (show e * Complex.exp (-(z / (b:ℂ))) =
    e * Complex.exp (-(w / (b:ℂ))) from hh)
  have hz' := abs_lt.mp (ha z hz.2)
  have hw' := abs_lt.mp (ha w hw.2)
  have hj := Complex.exp_inj_of_neg_pi_lt_of_le_pi hz'.1 hz'.2.le hw'.1 hw'.2.le he'
  exact (div_left_inj₀ (ofReal_ne_zero.mpr hb.ne')).mp (neg_injective hj)

theorem grows (hd : Tendsto d atTop atTop) (hk : 0 < k) :
    Tendsto (fun n => factor (d n) k) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (power_limit hd)
  exact pow_le_pow_right₀ (one_le_two (α := ℝ)) (by
    rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right _ hk)

end LeanLibrary.ReturnUniformization
