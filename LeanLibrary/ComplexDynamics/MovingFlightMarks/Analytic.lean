module

public import LeanLibrary.ComplexDynamics.MovingFlightMarks.Marks

/-! MovingFlightMarks — Analytic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlightMarks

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

open LeanLibrary.ReciprocalFlight LeanLibrary.FlightSelection
variable {F : ℂ → ℂ → ℂ} {X : ℂ → ℂ} {Y : ℂ → ℝ → ℂ}
variable {ρ t l r : ℝ} {e : ℂ} {J : Set ℝ} {N : ℕ}

theorem Marks.nonzero (h : Marks K D ρ J l r F X Y) (b : Level B K D)
    (ha : a ∈ ball (0:ℂ) ρ) (ht : t ∈ J) : Y a t ≠ 0 := by
  intro he
  have hh := h.y a ha t ht
  have hd := b.enough.unit
  have hk := b.toBounds.unit
  rw [he,show transit (F a) 0 = 0 by simp [transit,invertAt],zero_add,
    Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hh
  nlinarith

theorem Marks.endpoint (h : Marks K D ρ J l r F X Y) (b : Level B K D)
    (ha : a ∈ ball (0:ℂ) ρ) (k : ℕ) :
    ContinuousOn (fun t => mismatch F X Y k t a) J := by
  intro t ht
  have hg := ((transit_analytic (coeff_ne (h.base a ha)) (h.nonzero b ha ht)).continuousAt)
    |>.comp_continuousWithinAt (h.heights a ha t ht)
  exact continuousWithinAt_const.sub (continuousWithinAt_const.mul hg)

theorem Marks.analytic (h : Marks K D ρ J l r F X Y) (b : Level B K D)
    (ha : a ∈ ball (0:ℂ) ρ) (ht : t ∈ J)
    (hd : ∀ i ≤ k, atTime F X i a ≠ 0 ∧ ‖atTime F X i a‖ < radius) :
    AnalyticAt ℂ (mismatch F X Y k t) a := by
  have hh : AnalyticAt ℂ (uncurry F) (a,0) :=
    h.regular _ ⟨ha,mem_ball_self (by linarith [radius_pos])⟩
  have hc : ∀ᶠ u in 𝓝 a, F u ∈ baseClass := by
    filter_upwards [isOpen_ball.mem_nhds ha] with u hu using h.base u hu
  have hx := reciprocal hh hc (h.orbit ha (k := k) fun i hi => (hd i hi.le).2)
    (hd k le_rfl).1
  have hy := reciprocal hh hc (h.finish _ ht _ ha) (h.nonzero b ha ht)
  have he := (turn_jet.1 a trivial).pow k
  exact (he.mul hx).sub (he.mul hy)

end LeanLibrary.MovingFlightMarks
