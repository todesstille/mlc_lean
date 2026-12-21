module

public import LeanLibrary.ComplexDynamics.SecondTransitChart.Accuracy

/-! SecondTransitChart — Chart. -/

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

/-- The parameter s and the output are both recentered by a
translation. The linear part is the identity even for the other sign. -/
def endpoint (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (e : ℂ) (k : ℕ) (D : ℝ) (s : ℂ) :=
  let a := detune e k s
  transit (G a) (atTime G X k a) + D

structure Chart (D : ℝ) (P : ℂ → ℂ) : Prop where
  pos : 0 < D
  analytic : AnalyticOnNhd ℂ P (disc D)
  close : ∀ s ∈ disc D, ‖P s - (s+2*D)‖ ≤ D/1024

theorem incoming (h : Marks K D ρ J l r G X Y)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k) :
    Chart D (endpoint G X e k D) := by
  have hd : 0 < D := by linarith [b.large]
  refine ⟨hd,?_,?_⟩
  · intro s hs
    let a := detune e k s
    have hu : a ∈ ball (0:ℂ) ρ := b.offset he hk hs
    have hh : AnalyticAt ℂ (uncurry G) (a,0) :=
      h.regular _ ⟨hu,mem_ball_self (by linarith [radius_pos])⟩
    have hc : ∀ᶠ u in 𝓝 a, G u ∈ baseClass := by
      filter_upwards [isOpen_ball.mem_nhds hu] with u hu using h.base u hu
    have ho := (h.passage b he hk hs h.lo).1
    have hx := reciprocal hh hc (h.orbit hu (k := k) fun i hi => (ho i hi.le).2)
      (ho k le_rfl).1
    exact (hx.comp (f := detune e k) (FlightSelection.regular hd hs k e)).add analyticAt_const
  intro s hs
  have ha := b.offset he hk hs
  have hh := accuracy b.level (b.time k hk) he hs (h.base _ ha) (h.x _ ha)
  simp only [endpoint,atTime]
  rw [show ∀ x : ℂ, x + D - (s+2*D) = x - ((D:ℂ)+s) from fun x => by ring]
  exact hh

theorem physical (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (e : ℂ) (k : ℕ) (D : ℝ) (s : ℂ) :
    endpoint (base G) (scaled X) e k D s =
    readout G (phaseOf (detune e k s)) (lastMark G X e k s) + D := by
  simp only [endpoint,physical_time]
  rfl

end LeanLibrary.SecondTransitChart
