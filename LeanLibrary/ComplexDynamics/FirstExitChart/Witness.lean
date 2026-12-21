module

public import LeanLibrary.ComplexDynamics.FirstExitChart.Marker

/-! FirstExitChart — Witness. -/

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

/-- For any convergent displacement in rescaled angle, the limiting
chart meets the open parabolic basin. -/
theorem witness (H : Profile d u θ 1 t h F) (hv : Tendsto v atTop (𝓝 x)) (hx : x.re = 0)
    (he : ∀ n, θ n = Complex.exp (v n / (factor (d n) 1:ℂ))) :
    ∃ w ∈ half, F w ∈ basin := by
  let B := max ‖base‖ ‖t‖ + 1
  obtain ⟨j,hj,hhi⟩ := choose_start B h
  let w := ((2^(j+1) * green base - h : ℝ) : ℂ) + x
  have hw : w ∈ half := by
    change 0 < w.re
    rw [show w = _ + x from rfl,add_re,ofReal_re,hx,add_zero]
    exact sub_pos.mpr hhi
  have ht := H.moving hw
    ((continuous_ofReal.continuousAt.tendsto.comp (marker_limit H j)).add hv)
  refine ⟨w,hw,?_⟩
  rw [← interior_basin]
  refine inner_tip hj H.times H.phases ((le_max_right _ _).trans_lt (lt_add_one _))
    ((le_max_left _ _).trans_lt (lt_add_one _)) (ht.congr ?_)
  intro n
  exact shift (he n)

theorem carries (H : Profile d u θ 1 t h F) (hv : Tendsto v atTop (𝓝 x)) (hx : x.re = 0)
    (he : ∀ n, θ n = Complex.exp (v n / (factor (d n) 1:ℂ))) :
    MapsTo F half (escaping t 1) ∧ ∀ z ∈ half, value t 1 (F z) = h + z.re := by
  obtain ⟨w,hw,hr⟩ := witness H hv hx he
  refine H.carries hw ?_
  intro i hi
  rw [show i = 0 by omega,iterate_zero_apply]
  exact hr

end LeanLibrary.FirstExitChart
