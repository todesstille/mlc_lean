module

public import LeanLibrary.ComplexDynamics.FullTurnLift.Lift

/-! FullTurnLift — Bounds. -/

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

variable {c : ℂ} {B : ℝ} {M : ℕ}

theorem Cost.related (h : Cost c x z y w B l k) : RayClock.related c x y := by
  obtain ⟨i,j,_,_,he⟩ := h
  exact ⟨i,j,he⟩

theorem Cost.height (h : Cost c x z y w B l k) (ht : k*(B+l)+w.re-z.re ≤ M) :
    potential c y ≤ 2^M * potential c x := by
  obtain ⟨i,j,_,hh,he⟩ := h
  have hn : i ≤ j+M := by
    have hr : (i:ℝ) ≤ j+M := by linarith
    exact_mod_cast hr
  have he' : (2:ℝ)^i*potential c x = 2^j*potential c y := by
    rw [← quadratic_height,← quadratic_height,he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^j)
  rw [← he',← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
    (Polynomial.dynamicalGreen_nonneg (by simp) _)

theorem Cost.budget (h : Cost c x z y w B l k) (hb : B+l ≤ 2*((n:ℝ)+1))
    (hw : w.re-z.re ≤ (n:ℝ)+1) :
    potential c y ≤ 2^((2*k+1)*(n+1)) * potential c x := by
  apply h.height
  push_cast
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

/-- A fixed initial delay only enters once, irrespective of how many
representatives have been chosen along the projected orbit. -/
theorem arrive (d₀ : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
    (hn : C+l+2 ≤ n) (hC : 0 < C) (hx : ready n l i C δ Y u x)
    (hy : ready n l j C δ Y u y)
    (hc : crosses G u (printMark n i C δ Y u x) (printMark n j C δ Y u y) k)
    (hw : (clock n j C δ Y u y).re - (clock n i C δ Y u x).re ≤ (n:ℝ)+1) :
    related (plane n u) x y ∧
    potential (plane n u) y ≤ 2^((2*k+1)*(n+1)) * potential (plane n u) x := by
  obtain ⟨hl,hr⟩ := d₀.width_bound hu
  have h := lift d₀ hu (by linarith) (d₀.read hx) (d₀.read hy) hc
  exact ⟨h.related,h.budget (by linarith) hw⟩

end LeanLibrary.FullTurnLift
