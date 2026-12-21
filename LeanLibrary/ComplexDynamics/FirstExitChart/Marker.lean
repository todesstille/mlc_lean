module

public import LeanLibrary.ComplexDynamics.ExitAngle.Result

/-! A real reference point certifies escape in first-level imploded charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FirstExitChart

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

/-- Recenter at a multiple of the reference critical potential. -/
def marker (j n : ℕ) (u : ℂ) := factor n 1 * start j n - height n u 1 0

theorem marker_limit (H : Profile d u θ 1 t h F) (j : ℕ) :
    Tendsto (fun n => marker j (d n) (u n)) atTop
      (𝓝 ((2:ℝ)^(j+1) * green base - h)) := by
  refine (((real_limit.comp H.times).const_mul ((2:ℝ)^(j+1))).sub H.critical).congr ?_
  intro n
  simp only [comp_apply,marker,factor,Nat.mul_one,start,pow_succ]
  ring

theorem choose_start (B h : ℝ) :
    ∃ j, (∀ᶠ n in atTop, free B n (start j n)) ∧ h < 2^(j+1) * green base := by
  obtain ⟨i,hi⟩ := cutoff B
  have hp := positive_line on_real_line
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (h/green base) (by norm_num : (1:ℝ) < 2)
  let j := max i k
  refine ⟨j,?_,?_⟩
  · filter_upwards [hi,real_positive] with n hn hr
    intro w hw
    exact (hn w hw).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left i k)) hr.le)
  · exact ((div_lt_iff₀ hp).mp hk).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((le_max_right i k).trans (Nat.le_succ j))) hp.le)

theorem shift (he : e = Complex.exp (x / (factor n 1:ℂ))) :
    chart (plane n t) e (factor n 1) ((marker j n t : ℂ)+x) =
      point n (start j n) t := by
  have h : input e (factor n 1) ((marker j n t : ℂ)+x) =
      input 1 (factor n 1) (marker j n t) := by
    rw [input,input,he,← Complex.exp_add,one_mul,add_div]
    congr 1
    ring
  have hb : marker j n t = factor n 1 * (start j n - potential (plane n t) 0) := by
    rw [marker,TransitWindow.height,mul_sub]
  rw [chart,h,← chart,hb,real_point _ _ (pos_factor _ _)]
  rfl

end LeanLibrary.FirstExitChart
