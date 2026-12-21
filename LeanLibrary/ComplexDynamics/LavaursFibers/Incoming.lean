module

public import LeanLibrary.ComplexDynamics.LavaursFibers.Discrete

/-! LavaursFibers — Incoming. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursFibers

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

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)
variable {x y z t w : ℂ} {m k : ℕ} {S : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.LiftedFamily

theorem disk_in : ball (0:ℂ) (1/2) ⊆ basin :=
  fun x hx => ⟨0,(petal x 0).mpr (mem_ball_zero_iff.mp hx)⟩

theorem disk_coord : countableFibers coord (ball 0 (1/2)) := by
  have hc : countableFibers (lavaurs base) (ball 0 (1/2)) := by
    refine isolated ((JointTransit.analytic base).mono disk_in) isPreconnected_ball
      ⟨0,mem_ball_self (by norm_num),Q 0,?_,?_⟩
    · norm_num [quadraticMap,mem_ball_zero_iff,norm_div]
    · have h := incoming_iff.mp ⟨0,FlightTransport.origin⟩
      rw [critical_value,lavaurs,abel h,coord_eq FlightTransport.origin,zero_add]
      exact varies
  intro b
  refine (hc (trace (base+b))).mono ?_
  intro w hw
  exact ⟨hw.1,by rw [lavaurs,show coord w = b from hw.2]⟩

theorem step_countable (m : ℕ) {A : Set ℂ} (ha : A.Countable) :
    {z | Q^[m] z ∈ A}.Countable := by
  induction m with
  | zero => exact ha
  | succ k ih =>
    refine (quad_countableFibers.preimage ih).mono ?_
    intro z hz
    exact ⟨mem_univ _,(show Q^[k] (Q z) ∈ A from hz)⟩

theorem incoming_fibers : countableFibers coord basin := by
  intro b
  let S (k : ℕ) := {w ∈ ball (0:ℂ) (1/2) | coord w = b+k}
  have hh (k : ℕ) : (S k).Countable := disk_coord _
  have hu : (⋃ k : ℕ, {w | Q^[k] w ∈ S k}).Countable :=
    countable_iUnion (fun k => step_countable k (hh k))
  apply hu.mono
  intro w hw
  obtain ⟨k,hk⟩ := hw.1
  have hi := coord_eq (repeated_shift (represents hw.1) k)
  rw [show coord w = b from hw.2] at hi
  exact mem_iUnion.mpr ⟨k,mem_ball_zero_iff.mpr ((petal w k).mp hk),hi⟩

end LeanLibrary.LavaursFibers
