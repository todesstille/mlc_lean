module

public import LeanLibrary.ComplexDynamics.SecondTransitChart.Inverse

/-! SecondTransitChart — Result. -/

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

open LeanLibrary.MovingPhase
variable {P F H : ℂ → ℂ}

theorem Chart.displacement (h : Chart D P) (hs : s ∈ inner D) (hw : w ∈ inner D) :
    ‖(P s-P w)-(s-w)‖ ≤ (1/128:ℝ)*‖s-w‖ := by
  let g := fun x => x-P x
  have ha (x : ℂ) (hx : x ∈ inner D) : HasDerivAt g (1-deriv P x) x :=
    (hasDerivAt_id' x).sub (h.analytic x
      (closedBall_subset_closedBall (by linarith [h.pos]) hx)).differentiableAt.hasDerivAt
  have hh := (convex_closedBall (-2*(D:ℂ)) (D/8)).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := 1/128) (fun x hx => (ha x hx).differentiableAt)
    (fun x hx => by rw [(ha x hx).deriv];exact h.derivative hx) hw hs
  rw [norm_sub_rev (P s-P w),show s-w-(P s-P w)=g s-g w by unfold g; abel]
  exact hh

theorem Chart.bilipschitz (h : Chart D P) (hs : s ∈ inner D) (hw : w ∈ inner D) :
    (127/128)*dist s w ≤ dist (P s) (P w) ∧ dist (P s) (P w) ≤ (129/128)*dist s w := by
  have hd := h.displacement hs hw
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · rw [norm_sub_rev (P s-P w)] at hd
    linarith [norm_le_norm_sub_add (s-w) (P s-P w)]
  linarith [norm_le_norm_sub_add (P s-P w) (s-w)]

theorem Chart.injective (h : Chart D P) : InjOn P (inner D) := by
  intro s hs w hw he
  have hh := (h.bilipschitz hs hw).1
  rw [he,dist_self] at hh
  exact dist_le_zero.mp (by linarith)

/-- A phase path with a prescribed horizontal displacement cannot
collapse on the terminal reciprocal plane, even in a limit of periods. -/
theorem Chart.horizontal (h : Chart D P) (hs : s ∈ inner D) (hw : w ∈ inner D)
    (hx : ‖s-w‖ ≤ 2*(s.re-w.re)) :
    63/64*(s.re-w.re) ≤ (P s).re-(P w).re := by
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.displacement hs hw))).1
  rw [Complex.sub_re,Complex.sub_re,Complex.sub_re] at hh
  linarith

end LeanLibrary.SecondTransitChart
