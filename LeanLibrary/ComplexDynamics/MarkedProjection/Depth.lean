module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Separation

/-! MarkedProjection — Depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedProjection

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

def mark (z : ℂ) := turn (coord z)

theorem ordered (he : mark x = mark y) (t : ℂ) :
    (∃ j : ℕ, Q^[j] (lavaurs t x) = lavaurs t y) ∨
    (∃ j : ℕ, Q^[j] (lavaurs t y) = lavaurs t x) := by
  have hh : turn (coord y - coord x) = 1 := by
    rw [turn,mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact he.symm
  obtain ⟨i,hi⟩ := AbelSeam.turn_one_iff.mp hh
  rcases i with n|n
  · left
    refine ⟨n,?_⟩
    rw [lavaurs,lavaurs,TransitEnds.iterate,show t+coord x+n = t+coord y by
      linear_combination -hi]
  · right
    refine ⟨n+1,?_⟩
    rw [lavaurs,lavaurs,TransitEnds.iterate,
      show t+coord y+↑(n+1:ℕ) = t+coord x by
        simp only [Int.cast_negSucc] at hi
        push_cast at hi ⊢
        linear_combination hi]

theorem same_mark (he : mark x = mark y) (t : ℂ) :
    (lavaurs t x ∈ basin ↔ lavaurs t y ∈ basin) ∧
    (lavaurs t x ∈ K ↔ lavaurs t y ∈ K) ∧
    (lavaurs t x ∈ basin → mark (lavaurs t x) = mark (lavaurs t y)) := by
  have hf (w : ℂ) (j : ℕ) : (Q^[j] w ∈ basin ↔ w ∈ basin) ∧
      (w ∈ basin → mark (Q^[j] w) = mark w) := by
    induction j with
    | zero => exact ⟨Iff.rfl,fun _ => rfl⟩
    | succ j ih =>
      rw [iterate_succ_apply',HornContinuation.basin_invariant]
      refine ⟨ih.1,fun hw => ?_⟩
      rw [mark,JointTransit.abel (ih.1.mpr hw),AbelSeam.turn_shift]
      exact ih.2 hw
  rcases ordered he t with ⟨j,hj⟩|⟨j,hj⟩
  · rw [← hj]
    exact ⟨(hf _ _).1.symm,(filled_iter_iff _ _ _).symm,fun h => ((hf _ _).2 h).symm⟩
  · rw [← hj]
    exact ⟨(hf _ _).1,filled_iter_iff _ _ _,fun h => (hf _ _).2 ((hf _ _).1.mp h)⟩

theorem same_flight (he : mark x = mark y) (t : ℂ) (hk : 0 < k) (hx : ready t k x) :
    ((lavaurs t)^[k] x ∈ basin ↔ (lavaurs t)^[k] y ∈ basin) ∧
    ((lavaurs t)^[k] x ∈ K ↔ (lavaurs t)^[k] y ∈ K) ∧
    ((lavaurs t)^[k] x ∈ basin → mark ((lavaurs t)^[k] x) = mark ((lavaurs t)^[k] y)) := by
  induction k, hk using Nat.le_induction with
  | base => exact same_mark he t
  | succ k hk ih =>
    have hh := (ih (fun _ hl => hx _ (Nat.lt_succ_of_lt hl))).2.2 (hx k (Nat.lt_succ_self _))
    rw [iterate_succ_apply',iterate_succ_apply']
    exact same_mark hh t

def stops (t : ℂ) (k : ℕ) (z : ℂ) := ready t k z ∧ (lavaurs t)^[k] z ∉ basin

theorem length (hx : stops t k x) (hy : stops t j y) (hk : 0 < k) (hj : 0 < j)
    (he : mark x = mark y) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact (hx.2 ((same_flight he t hk hx.1).1.mpr (hy.1 k h))).elim
  · exact h
  · exact (hy.2 ((same_flight he.symm t hj hy.1).1.mpr (hx.1 j h))).elim

end LeanLibrary.MarkedProjection
