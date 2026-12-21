module

public import LeanLibrary.ComplexDynamics.RayCutTest.Lengths

/-! RayCutTest — Test. -/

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

def misses (x y : ℂ) : Prop := x ≠ y ∧ x ≠ -y

theorem misses_of_size (h : ‖x‖ < ‖y‖) : misses x y :=
  ⟨fun h' => h.ne (congrArg norm h'),fun h' => h.ne (by rw [h',norm_neg])⟩

theorem avoid_both (hc : Continuous P) (hp : oneAngle c P)
    (ha : potential c 0 < a) (hab : a ≤ b)
    (hi : ∀ s, misses (P s) (upperRay c 1 a))
    (ho : ∀ s, misses (P s) (upperRay c 1 b))
    (he : ∀ r ∈ Icc a b, misses (P 0) (upperRay c 1 r)) (s : J) (ht : t ∈ Icc a b) :
    misses (P s) (upperRay c 1 t) := by
  refine ⟨avoids hc hp norm_one ha (fun i => (hi i).1) (fun i => (ho i).1)
    (fun r hr => (he r hr).1) s ht,?_⟩
  rw [← reflected (ha.trans_le ht.1)]
  refine avoids hc hp (by simp : ‖(-1:ℂ)‖ = 1) ha ?_ ?_ ?_ s ht
  · intro i; rw [reflected ha]; exact (hi i).2
  · intro i; rw [reflected (ha.trans_le hab)]; exact (ho i).2
  · intro r hr; rw [reflected (ha.trans_le hr.1)]; exact (he r hr).2

structure Test (P A : J → ℂ) (a : ℝ) : Prop where
  moves : Continuous A
  real : (A 0).im = 0
  small : ∀ s, ‖A s‖ ≤ 1
  free : ∀ s, potential (A s) 0 < a
  order : a ≤ Real.log 16
  inner : ∀ t s, misses (P t) (upperRay (A s) 1 a)
  size : ∀ t, ‖upperRay (A 0) 1 a‖ < ‖P t‖ ∧ ‖P t‖ < 4
  bottom : ∀ s r, a ≤ r → misses (P 0) (upperRay (A s) 1 r)
  top : ∀ s r, a ≤ r → misses (P 1) (upperRay (A s) 1 r)

theorem Test.outer (h : Test P A a) (t s : J) :
    misses (P t) (upperRay (A s) 1 (Real.log 16)) :=
  misses_of_size ((h.size t).2.trans ((show (4:ℝ) < 5 by norm_num).trans
    (far (h.small s) ((h.free s).trans_le h.order))))

end LeanLibrary.RayCutTest
