module

public import LeanLibrary.ComplexDynamics.ReturnUniformization.Univalent

/-! ReturnUniformization — Identification. -/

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

theorem match_real_axis {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f half)
    (hg : AnalyticOnNhd ℂ g half) (h : ∀ a : ℝ, 0 < a → f a = g a) : EqOn f g half := by
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 1) (𝓝[≠] (↑(1:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => (ne_of_gt (show 1 < x from hx)) (ofReal_injective e)
  refine hf.eqOn_of_preconnected_of_frequently_eq hg half_convex.isPreconnected
    (by norm_num [half] : (↑(1:ℝ):ℂ) ∈ half) (ht.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x (zero_lt_one.trans hx)

def output (e : ℂ) (h : ℝ) (z : ℂ) := chart (1/4) e 1 (h+z)

theorem output_analytic (he : ‖e‖ = 1) (hh : 0 ≤ h) :
    AnalyticOnNhd ℂ (output e h) half := by
  refine (regular he one_pos _).comp (f := fun w => (h:ℂ)+w)
    (fun z _ => analyticAt_const.add analyticAt_id) ?_
  intro z hz
  change 0 < ((h:ℂ)+z).re
  rw [add_re,ofReal_re]
  exact add_pos_of_nonneg_of_pos hh hz

theorem output_real (e : ℂ) (a h : ℝ) :
    output e h a = upperRay (1/4) e (h+a) := by
  have he := real_point (1/4) e one_pos (h+a)
  rw [zero_cusp,sub_zero,one_mul,ofReal_add] at he
  exact he

theorem identifies {S : Set ℂ} (H : Lift S t k h F e) (hh : 0 ≤ h) :
    EqOn ((lavaurs t)^[k] ∘ F) (output e h) half := by
  apply match_real_axis _ (output_analytic H.unit hh)
  · intro a ha; rw [comp_apply,H.angle a ha,output_real]
  · exact ((ready_open t k).2.analyticOnNhd (ready_open t k).1).comp
      H.analytic (fun z hz => (H.carries hz).1)

end LeanLibrary.ReturnUniformization
