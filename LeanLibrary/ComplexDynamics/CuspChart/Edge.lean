module

public import LeanLibrary.ComplexDynamics.CuspChart.Dynamics

/-! CuspChart — Edge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspChart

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

abbrev Primary (d : ℕ → ℕ) (u : ℕ → ℂ) (t : ℂ) (F : ℂ → ℂ) :=
  Profile d u (fun _ => 1) 1 t 0 F

theorem Primary.sheet (H : Primary d u t F) : Sheet t 1 F := by
  have hh := FirstExitChart.carries (v := fun _ => 0) H tendsto_const_nhds rfl
    (by intro i; simp)
  have ho : (1:ℂ) ∈ half := by simp [half]
  exact LavaursBoundary.sheet (e := 1) H Nat.one_pos ho (hh.1 ho).1
    (by simp [outAngle,squareIter])

theorem double_half (hw : w ∈ half) : 2*w ∈ half := by
  show 0 < (2*w).re
  rw [two_mul,add_re]
  exact add_pos hw hw

theorem Primary.doubles (H : Primary d u t F) (hw : w ∈ half) : Q (F w) = F (2*w) := by
  have h : Profile d u (fun _ => (1:ℂ)^2) 1 t 0 F := by simpa using H
  simpa using doubling H h hw

theorem double_edge (hw : w ∈ edge) : 2*w ∈ edge := by
  show 0 ≤ (2*w).re
  rw [two_mul,add_re]
  exact add_nonneg hw hw

theorem Primary.doubles_edge (H : Primary d u t F) (hE : Extension F x) (hw : w ∈ edge) :
    Q (extendFrom half F w) = extendFrom half F (2*w) := by
  have ha := approach_half hw
  have hb : Tendsto (fun r : ℝ => 2*(w+r)) (𝓝[>] (0:ℝ)) (𝓝[half] (2*w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(LavaursBoundary.approach _).const_mul _,
      (tendsto_nhdsWithin_iff.mp ha).2.mono fun _ hr => double_half hr⟩
  have hl := (((hE.finite w hw).comp ha).pow 2).add_const ((1:ℂ)/4)
  refine tendsto_nhds_unique hl (((hE.finite _ (double_edge hw)).comp hb).congr' ?_)
  filter_upwards [(tendsto_nhdsWithin_iff.mp ha).2] with r hr
  exact (H.doubles hr).symm

theorem fixed_cusp (hx : Q x = x) : x = 1/2 := by
  unfold quadraticMap at hx
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination hx

end LeanLibrary.CuspChart
