module

public import LeanLibrary.ComplexDynamics.FullTurnLift.Cost

/-! FullTurnLift — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnLift

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

variable (d₀ : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
include d₀ hu

theorem equal (hx : Reading n l C Y u x z) (hy : Reading n l C Y u y w) (he : turn z = turn w) :
    Cost (plane n u) x z y w (width n C u) l 0 := by
  obtain ⟨i,hi,hi',he₁⟩ := hx
  obtain ⟨j,hj,hj',he₂⟩ := hy
  obtain ⟨p,q,hg,hh⟩ := LiftedHorn.same (d₀.panel hu)
    (show z+i ∈ OrbitComparison.band (width n C u+1) from
      ⟨hi,by linarith [Nat.cast_nonneg (α := ℝ) l]⟩)
    (show w+j ∈ OrbitComparison.band (width n C u+1) from
      ⟨hj,by linarith [Nat.cast_nonneg (α := ℝ) l]⟩)
    (by rwa [turn_shift,turn_shift])
  rw [add_re,add_re,natCast_re,natCast_re] at hg
  refine ⟨p+i,q+j,by push_cast;linarith,by push_cast;linarith,?_⟩
  rw [iterate_add_apply,iterate_add_apply _ q j]
  change (quadraticMap (param (angle n u)))^[p] _ =
    (quadraticMap (param (angle n u)))^[q] _
  unfold plane
  rw [he₁,he₂];exact hh

theorem lift (hb : 2+(l:ℝ) ≤ width n C u+1)
    (hx : Reading n l C Y u x z) (hy : Reading n l C Y u y w)
    (hc : crosses G u (turn z) (turn w) k) :
    Cost (plane n u) x z y w (width n C u) l k := by
  induction k generalizing y w with
  | zero => exact equal d₀ hu hx hy hc.2
  | succ k ih =>
    obtain ⟨t,ht,ht',he⟩ := left_sheet (hc.1 k (by omega)).1
    have hr : Reading n l C Y u (row n Y u t) t := by
      refine ⟨0,by simpa using ht,?_,by simp [row]⟩
      simp only [Nat.cast_zero,add_zero];linarith
    have hh := ih hr ⟨fun i hi => hc.1 i (by omega),he.symm⟩
    refine hh.add ?_
    have ht₀ := (hc.1 k (by omega)).2
    have ha := hc.2
    rw [iterate_succ_apply',← he] at ha
    obtain ⟨i,j,h₁,h₂,hg⟩ := compare_read (d₀.panel hu) hr hy
      (by rw [multiplier_eq,he];exact d₀.domain hu ht₀)
      (by rw [multiplier_eq];exact ha)
    exact ⟨i,j,by simpa using h₁.le,by simpa using h₂,hg⟩

end LeanLibrary.FullTurnLift
