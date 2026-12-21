module

public import LeanLibrary.ComplexDynamics.SuccessiveCharts.Witness

/-! SuccessiveCharts — Transfer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SuccessiveCharts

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

open LeanLibrary.CuspAccess

theorem real_pass (he : periodicDirection (n+1) e) (ha : 0 < a) :
    pass n t (chart (plane n t) e (factor n (k+1)) a) =
      chart (plane n t) e (factor n k) ((height n t (k+1) 0 + a - height n t k 0:ℝ):ℂ) := by
  let c := plane n t
  let b := factor n (k+1)
  let r := potential c 0 + a/b
  have hb : 0 < b := pos_factor _ _
  have hr : potential c 0 < r := lt_add_of_pos_right _ (div_pos ha hb)
  have he' : b*(r-potential c 0) = a := by
    unfold r
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hb.ne']
  have hv := real_point c e hb r
  rw [he'] at hv
  have hx : factor n k * (2^(n+1)*r-potential c 0) =
      height n t (k+1) 0 + a - height n t k 0 := by
    rw [mul_sub,← mul_assoc,show factor n k * 2^(n+1) = b from
      (show factor n k * 2^(n+1) = factor n (k+1) by rw [scale];simp [factor])]
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
    rfl
  change (quadraticMap c)^[n+1] (chart c e b a) = _
  rw [hv,upper_iterate he.1 hr,he.2,← hx,real_point _ _ (pos_factor _ _)]

theorem transfer (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hs : secure F) (he : ∀ i, periodicDirection (d i+1) (θ i)) (hw : w ∈ half) :
    lavaurs t (G w) = F (h+w) := by
  have hi := inside H G' hs
  have he' : MapsTo (fun z : ℂ => h+z) half half := by
    intro z hz
    show 0 < ((h:ℂ)+z).re
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos G'.nonnegative hz
  suffices EqOn (lavaurs t ∘ G) (F ∘ fun z : ℂ => h+z) half from this hw
  refine match_real_axis ((JointTransit.analytic t).comp G'.analytic hi)
    (H.analytic.comp (by intro z _; fun_prop) he') (fun a ha => ?_)
  have hz : (a:ℂ) ∈ half := by simpa [half] using ha
  have hh := (transit_joint (hi hz) t).comp
    (H.times.prodMk (H.phases.prodMk_nhds (G'.point hz)))
  have ht := continuous_ofReal.continuousAt.tendsto.comp
    ((G'.critical.add_const a).sub H.critical)
  rw [sub_zero,ofReal_add] at ht
  exact tendsto_nhds_unique hh ((H.moving (he' hz) ht).congr fun i =>
    (real_pass (k := k) (t := u i) (he i) ha).symm)

end LeanLibrary.SuccessiveCharts
