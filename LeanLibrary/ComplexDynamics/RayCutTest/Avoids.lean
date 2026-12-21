module

public import LeanLibrary.ComplexDynamics.SlidingCuts.Result

/-! A single-ray path cannot traverse the two cuts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayCutTest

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
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)
variable {P A : J → ℂ} {c x y u z : ℂ} {a b t : ℝ} {j n : ℕ}

/-- Only the part above the critical level needs the univalent chart.
There is no lower bound for heights on the rest of the path. -/
def oneAngle (c : ℂ) (P : J → ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s, potential c 0 < potential c (P s) →
    P s = upperRay c v (potential c (P s))

theorem avoids (hc : Continuous P) (hp : oneAngle c P) (hu : ‖u‖ = 1)
    (ha : potential c 0 < a) (hi : ∀ s, P s ≠ upperRay c u a)
    (ho : ∀ s, P s ≠ upperRay c u b)
    (he : ∀ r ∈ Icc a b, P 0 ≠ upperRay c u r) (s : J) (ht : t ∈ Icc a b) :
    P s ≠ upperRay c u t := by
  intro h
  obtain ⟨v,hv,hm⟩ := hp
  have hh : potential c (P s) = t := (congrArg (potential c) h).trans (upper_height hu (ha.trans_le ht.1))
  have he' := hm s ((ha.trans_le ht.1).trans_eq hh.symm)
  rw [hh] at he'
  have hu' := (RayClock.separate hv hu (ha.trans_le ht.1) (ha.trans_le ht.1)
    (he'.symm.trans h)).1
  subst v
  let V (r : J) := potential c (P r)
  have hc₀ := continuous_green_pair.comp'
    (show Continuous (fun t => (c,P t)) from continuous_const.prodMk hc)
  have hc' : Continuous V := hc₀
  change V s = t at hh
  rcases le_or_gt a (V 0) with h₁|h₁
  · rcases le_or_gt (V 0) b with h₂|h₂
    · exact he _ ⟨h₁,h₂⟩ (hm 0 (ha.trans_le h₁))
    · obtain ⟨r,hr⟩ := intermediate_value_univ s 0 hc' (show b ∈ Icc (V s) (V 0) from
        ⟨hh.le.trans ht.2,h₂.le⟩)
      change potential c (P r) = b at hr
      have hh' := hm r ((ha.trans_le (ht.1.trans ht.2)).trans_eq hr.symm)
      rw [hr] at hh'
      exact ho r hh'
  · obtain ⟨r,hr⟩ := intermediate_value_univ 0 s hc' (show a ∈ Icc (V 0) (V s) from
      ⟨h₁.le,ht.1.trans hh.ge⟩)
    change potential c (P r) = a at hr
    have hh' := hm r (ha.trans_eq hr.symm)
    rw [hr] at hh'
    exact hi r hh'

theorem reflected (ht : potential c 0 < t) :
    upperRay c (-1) t = -upperRay c 1 t := by
  rw [upperRay,upperRay,show rayInput c (-1) t = -rayInput c 1 t by
    simp [rayInput,radiusPoint,neg_div],negative_high (basin_series c) (upper_input norm_one ht)]

end LeanLibrary.RayCutTest
