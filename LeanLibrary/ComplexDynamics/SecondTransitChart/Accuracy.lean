module

public import LeanLibrary.ComplexDynamics.SecondCrossingStrip.Result

/-! A univalent chart for terminal time across the second flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondTransitChart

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

open LeanLibrary.ReturningHalfPlane
variable {J : Set ℝ} {l r : ℝ} {w : ℂ}

/-- The terminal reciprocal coordinate itself, with no accumulated
rotation factor and with no reference to a target. -/
theorem accuracy (b : Level B K D) (ht : Long B D k)
    (he : e = 1 ∨ e = -1) (hs : s ∈ disc D)
    (hf : f ∈ baseClass) (hx : 4*K * ‖transit f z - D‖ ≤ D) :
    let a := detune e k s
    let y := (twist f (turn a))^[k] z
    ‖transit f y - ((D:ℂ)+s)‖ ≤ D/1024 := by
  intro a y
  have hh := disc_iff.mp hs
  have h := ht.window b he hh
  have hr := (flight b h hf hx).2
  obtain ⟨_,h₂⟩ := ht.accuracy h
  have hk := b.toBounds.large
  have hd := b.enough.unit
  have hx' : ‖transit f z - D‖ ≤ D/8192 := by nlinarith [norm_nonneg (transit f z - D)]
  have ha : ‖turn a ^ k * transit f y - ((D:ℂ)+s)‖ ≤ D/2048 := by
    change ‖path f (detune e k s) z k - ((D:ℂ)+s)‖ ≤ _
    rw [show path f (detune e k s) z k - ((D:ℂ)+s) =
      (path f (detune e k s) z k - (transit f z+s))+(transit f z-D) by ring]
    exact ((norm_add_le ..).trans (add_le_add hr hx')).trans (by linarith [b.precision])
  have hy : ‖transit f y+D‖ ≤ D/2 := by
    apply left_time hd h₂
    change ‖turn a ^ k * transit f y + D‖ ≤ _
    rw [show turn a ^ k * transit f y + D =
      (turn a ^ k * transit f y - ((D:ℂ)+s)) + (s+2*D) by ring]
    exact ((norm_add_le ..).trans (add_le_add ha hh)).trans (by linarith)
  have hy' : ‖transit f y‖ ≤ 2*D := by
    have hh' := norm_le_norm_sub_add (transit f y) (-(D:ℂ))
    rw [sub_neg_eq_add,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hh'
    linarith
  have hw : ‖(turn a ^ k - 1)*transit f y‖ ≤ 1/8192*(2*D) := by
    rw [norm_mul];exact mul_le_mul h₂ hy' (norm_nonneg _) (by norm_num)
  rw [show transit f y - ((D:ℂ)+s) =
    (turn a ^ k * transit f y - ((D:ℂ)+s)) - (turn a ^ k - 1)*transit f y by ring]
  exact (norm_sub_le_of_le ha hw).trans (by linarith)

end LeanLibrary.SecondTransitChart
