module

public import LeanLibrary.ComplexDynamics.CanonicalRayCharts.Postcritical

/-! CanonicalRayCharts — Exit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CanonicalRayCharts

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

theorem critical_mark (hd : deriv trace t = 0) : trace t ∈ basin ∧ mark (trace t) = 1 := by
  obtain ⟨n,hn,he⟩ := critical_trace hd
  rw [he]
  clear he hn
  induction n with
  | zero =>
    exact ⟨(nonescaping 0).2,by simp [mark,coord_eq FlightTransport.origin,turn_jet.2.1]⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨(HornContinuation.basin_invariant _).mpr ih.1,?_⟩
    rw [mark,abel ih.1,AbelSeam.turn_shift]
    exact ih.2

theorem regular_exit (hx : stops t (k+1) x)
    (hc : ∀ j ≤ k+1, (lavaurs t)^[j] 0 ∈ basin) :
    AnalyticAt ℂ (lavaurs t) x ∧ deriv (lavaurs t) x ≠ 0 := by
  obtain ⟨hb,hm,_⟩ := regular_mark hx (Nat.succ_pos _) (hc _ le_rfl)
  have he : deriv trace (t + coord x) ≠ 0 := by
    intro hd
    have hh : lavaurs t x ∈ basin ∧ mark (lavaurs t x) = 1 := critical_mark hd
    cases k with
    | zero => exact hx.2 hh.1
    | succ k =>
      have hr : stops t (k+1) (lavaurs t x) := by
        constructor
        · intro i hi
          rw [← iterate_succ_apply]
          exact hx.1 _ (by omega)
        · rw [← iterate_succ_apply]; exact hx.2
      exact (regular_mark hr (Nat.succ_pos _) (hc _ (by omega))).2.1 hh.2
  let f : ℂ → ℂ := fun z => t + coord z
  have ha : AnalyticAt ℂ f x := analyticAt_const.fun_add (incoming_analytic _ hb)
  have hh : HasDerivAt f (deriv coord x) x :=
    (incoming_analytic _ hb).differentiableAt.hasDerivAt.const_add t
  have hb' := first_entire (f x) (mem_univ _)
  have hm' : lavaurs t = trace ∘ f := rfl
  rw [hm']
  constructor
  · exact AnalyticAt.comp (f := f) hb' ha
  · rw [(hb'.differentiableAt.hasDerivAt.comp x hh).deriv]
    exact mul_ne_zero he (incoming_free hb hm)

theorem inverse_exit (hx : stops t k x) (hk : 0 < k)
    (hc : ∀ j ≤ k, (lavaurs t)^[j] 0 ∈ basin) :
    ∃ U ∈ 𝓝 x, InjOn (lavaurs t) U := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨ha,hd⟩ := regular_exit hx hc
    exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mpr hd

end LeanLibrary.CanonicalRayCharts
