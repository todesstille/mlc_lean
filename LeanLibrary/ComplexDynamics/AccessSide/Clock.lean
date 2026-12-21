module

public import LeanLibrary.ComplexDynamics.PeriodicAnchor.Result

/-! Orientation of the principal access relative to the separating circle. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AccessSide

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

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

open LeanLibrary.PeriodicAnchor

/-- The clock is translated so that the separating meridian is real. -/
def time (F : ℂ → ℂ) (z : ℂ) := coord (F z) - base

theorem time_analytic (H : Primary d u t F) : AnalyticOnNhd ℂ (time F) half := by
  intro z hz
  exact ((incoming_analytic _ (H.sheet.inside hz)).comp (H.analytic _ hz)).fun_sub analyticAt_const

theorem real_time (H : Primary d u t F) (ht : t.im = 0) (hr : 0 < r) :
    (time F r).im = 0 := by
  have hh := HornNormalization.earlier_gap (t + coord (F r))
  have he : (t + coord (F r) - base).im = 0 := by
    refine tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hh)
      (tendsto_const_nhds.congr fun n => ?_)
    have hv := CanonicalRayCharts.backward_value H (real_half hr) n
    rw [show (r:ℂ)/2^n = ((r/2^n:ℝ):ℂ) by push_cast; rfl,output_real,zero_add] at hv
    have hu := real_ray (c := (1:ℂ)/4) (by norm_num) (a := r/2^n)
      (by rw [zero_cusp]; positivity)
    simp [HornNormalization.position_formula,inv_im,hv,hu,-one_div]
  simpa only [time,sub_im,add_im,ht,zero_add] using he

theorem time_step (H : Primary d u t F) (hw : w ∈ half) :
    time F (2*w) = time F w + 1 := by
  rw [time,← H.doubles hw,abel (H.sheet.inside hw),time]
  ring

theorem time_injective (H : Primary d u t F) (ht : t.im = 0) : InjOn (time F) half := by
  intro x hx y hy he
  apply H.sheet.one hx hy
  have hc : ∀ n : ℕ, coord (Q^[n] (F x)) = coord (Q^[n] (F y)) := by
    intro n
    induction n with
    | zero => exact sub_left_inj.mp (show coord (F x) - base = coord (F y) - base from he)
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',abel (commutes_iterate t (H.sheet.inside hx) n).1,
        abel (commutes_iterate t (H.sheet.inside hy) n).1,ih]
  obtain ⟨m,hm,hm'⟩ := ((IncomingBasin.reaches (H.sheet.inside hx)).and
    (IncomingBasin.reaches (H.sheet.inside hy))).exists
  have ha : 4 < (recPos (F x) (4+m)).re := by
    have := march hm 4
    norm_num at this
    linarith
  have hb : 4 < (recPos (F y) (4+m)).re := by
    have := march hm' 4
    norm_num at this
    linarith
  exact same_right (right_orbit H ht hx) (right_orbit H ht hy)
    (late_injective ha hb (hc (4+m)))

end LeanLibrary.AccessSide
