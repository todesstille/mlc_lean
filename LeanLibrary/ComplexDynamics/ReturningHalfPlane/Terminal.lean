module

public import LeanLibrary.ComplexDynamics.ReturningHalfPlane.Time

/-! ReturningHalfPlane — Terminal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturningHalfPlane

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.RepellingFatou
open LeanLibrary.FlightSelection LeanLibrary.MovingFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.InouShishikuraDomain LeanLibrary.RootPetal
variable {e u : ℂ} {n N : ℕ} {ρ : ℝ} {G : ℂ → ℂ → ℂ} {Y : ℂ → ℝ → ℂ} {X : ℂ → ℂ}

theorem terminal (b : Level B K D) (ht : Long B D k)
    (he : e = 1 ∨ e = -1) (hs : s ∈ disc D)
    (hf : f ∈ baseClass) (hx : 4*K * ‖transit f z - D‖ ≤ D) :
    0 < ((twist f (turn (detune e k s)))^[k] z).re := by
  have hh : ‖s+2*D‖ ≤ D/4 := by
    simpa [disc,mem_closedBall,dist_eq_norm] using hs
  have h := ht.window b he hh
  have hr := (flight b h hf hx).2
  obtain ⟨h₁,h₂⟩ := ht.accuracy h
  have hk := b.toBounds.large
  have hd := b.enough.unit
  have hx' : ‖transit f z - D‖ ≤ D/8192 := by nlinarith [norm_nonneg (transit f z - D)]
  apply right hf hd
  refine left_time hd h₂ ?_
  change ‖path f (detune e k s) z k + D‖ ≤ D/3
  rw [show path f (detune e k s) z k + D =
    (path f (detune e k s) z k - (transit f z + s)) + (transit f z - D) + (s+2*D) by ring]
  exact ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add hr hx')) hh)).trans (by linarith [b.precision])

def lastMark (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (e : ℂ) (k : ℕ) (s : ℂ) :=
  let u := phaseOf (detune e k s)
  (horn G u)^[k] (X u)

variable {J : Set ℝ} {l r : ℝ}

theorem negative
    (h : Marks K D ρ J l r (base G) (scaled X) Y)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D) :
    (lastMark G X e k s).re < 0 := by
  have ha := b.offset he hk hs
  have hh : 0 < (atTime (base G) (scaled X) k (detune e k s)).re :=
    terminal b.level (b.time k hk) he hs (h.base _ ha) (h.x _ ha)
  rw [physical_time,Complex.mul_re,criticalValue] at hh
  norm_num at hh
  unfold lastMark
  linarith

end LeanLibrary.ReturningHalfPlane
