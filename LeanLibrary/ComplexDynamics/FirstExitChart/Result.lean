module

public import LeanLibrary.ComplexDynamics.FirstExitChart.Angle

/-! FirstExitChart — Result. -/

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

/-- The two boundary directions are a = 1 and a = 2.
No integrality of a is needed for non-degeneration. -/
theorem first_component
    (H : Profile d u (fun n => direction (a * firstAngle (d n+1))) 1 t h F) :
    MapsTo F half (escaping t 1) ∧ ∀ z ∈ half, value t 1 (F z) = h + z.re := by
  exact carries H (displaced H.times a) (by simp) (fun n => exact_angle a (d n))

theorem first_height (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => height (d n) (u n) 1 0) atTop (𝓝 (green t)) := by
  refine (moving_green hd hu).congr ?_
  intro n
  rw [TransitWindow.height,factor,Nat.mul_one,pow_succ,scaled,(critical_height _).1,mul_assoc]

/-- Every sample on this direction at convergent positive excess height
has a subsequential limit in E¹ with exactly the specified outgoing height. -/
theorem sample_exit {ρ : ℕ → ℝ} (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hr : Tendsto (fun n => factor (d n) 1 * ρ n) atTop (𝓝 r)) (ha : green t < r)
    (a : ℝ) :
    ∃ (l : ℕ → ℕ) (z : ℂ), StrictMono l ∧ z ∈ escaping t 1 ∧ value t 1 z = r ∧
      Tendsto (fun n => upperRay (plane (d (l n)) (u (l n)))
        (direction (a * firstAngle (d (l n)+1))) (ρ (l n))) atTop (𝓝 z) := by
  let θ (n : ℕ) := direction (a * firstAngle (d n+1))
  have hh := first_height hd hu
  obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract (θ := θ) hd hu
    (fun n => direction_norm _) hh
  have hw : ((r-green t:ℝ):ℂ) ∈ half := by
    change 0 < (↑(r-green t) : ℂ).re
    rw [ofReal_re]; exact sub_pos.mpr ha
  have hm := first_component (a := a) hG
  refine ⟨l,_,hl,hm.1 hw,?_,?_⟩
  · rw [hm.2 _ hw,ofReal_re]; ring
  · have hs := (continuous_ofReal.continuousAt.tendsto.comp (hr.sub hh)).comp hl.tendsto_atTop
    refine (hG.moving hw hs).congr ?_
    intro n
    simp only [comp_apply,frame,θ,TransitWindow.height,← mul_sub]
    rw [real_point _ _ (pos_factor _ _)]

end LeanLibrary.FirstExitChart
