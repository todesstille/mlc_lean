module

public import LeanLibrary.ComplexDynamics.BottcherWindow.Result

/-! The angular label of the rescaled chart in Kapiamba (v1), Proposition 3.5. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExitAngle

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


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

/-- The angular label can vary with the parameter. -/
theorem ray_limit {ρ : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hθ : Tendsto θ atTop (𝓝 e)) (hr : Tendsto ρ atTop (𝓝 r))
    (he : ‖e‖ = 1) (ha : potential c 0 < r) :
    Tendsto (fun n => upperRay (u n) (θ n) (ρ n)) atTop (𝓝 (upperRay c e r)) := by
  have hb : Tendsto (fun n => rayInput (u n) (θ n) (ρ n)) atTop (𝓝 (rayInput c e r)) :=
    (hθ.mul (continuous_ofReal.continuousAt.tendsto.comp hr.neg.rexp)).div
      (continuous_ofReal.continuousAt.tendsto.comp
        (continuous_basin_radius.continuousAt.tendsto.comp hu))
      (ofReal_ne_zero.mpr (basin_range _).1.ne')
  exact (basin_joint (p := (c,rayInput c e r)) (upper_input he ha)).tendsto.comp
    (hu.prodMk_nhds hb)

theorem zero_cusp : potential (1/4) 0 = 0 :=
  potential_zero.mpr (stays_filled (incoming_iff.mp ⟨0,FlightTransport.origin⟩))

def outAngle (n k : ℕ) (e : ℂ) := squareIter ((n+1)*k) e

theorem norm_angle (he : ‖e‖ = 1) (n k : ℕ) : ‖outAngle n k e‖ = 1 := by
  rw [outAngle,squareIter,norm_pow,he,one_pow]

theorem real_step (he : ‖e‖ = 1) (ha : 0 < a) :
    (pass n t)^[k] (chart (plane n t) e (factor n k) a) =
      upperRay (plane n t) (outAngle n k e) (height n t k 0 + a) := by
  let c := plane n t
  let b := factor n k
  let r := potential c 0 + a/b
  have hb : 0 < b := pos_factor _ _
  have hr : potential c 0 < r := lt_add_of_pos_right _ (div_pos ha hb)
  have he' : b*(r-potential c 0) = a := by
    unfold r
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hb.ne']
  have hv := real_point c e hb r
  rw [he'] at hv
  have hx : b*r = height n t k 0 + a := by
    change b*(potential c 0 + a/b) = b*potential c 0 + a
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
  unfold pass
  rw [← iterate_mul,← hx]
  change (quadraticMap c)^[(n+1)*k] (chart c e b a) = _
  rw [hv]
  exact upper_iterate he hr _

end LeanLibrary.ExitAngle
