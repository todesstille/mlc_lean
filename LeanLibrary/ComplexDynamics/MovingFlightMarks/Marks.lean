module

public import LeanLibrary.ComplexDynamics.MovingFlightMarks.Jet

/-! MovingFlightMarks — Marks. -/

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

/-- All mark estimates are in the unscaled physical variable of the
base class. The last condition is an actual one-step orbit identity. -/
structure Marks (K D ρ : ℝ) (J : Set ℝ) (l r : ℝ)
    (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (Y : ℂ → ℝ → ℂ) : Prop where
  pos : 0 < ρ
  connected : IsPreconnected J
  lo : l ∈ J
  hi : r ∈ J
  base : ∀ a ∈ ball (0:ℂ) ρ, F a ∈ baseClass
  regular : AnalyticOnNhd ℂ (uncurry F) (ball (0:ℂ) ρ ×ˢ ball (0:ℂ) (2*radius))
  rotates : ∀ a ∈ ball (0:ℂ) ρ, ‖turn a‖ ≤ 2
  start : AnalyticOnNhd ℂ X (ball 0 ρ)
  finish : ∀ t ∈ J, AnalyticOnNhd ℂ (fun a => Y a t) (ball 0 ρ)
  heights : ∀ a ∈ ball (0:ℂ) ρ, ContinuousOn (Y a) J
  x : ∀ a ∈ ball (0:ℂ) ρ, 4*K * ‖transit (F a) (X a) - D‖ ≤ D
  y : ∀ a ∈ ball (0:ℂ) ρ, ∀ t ∈ J, 4*K * ‖transit (F a) (Y a t) + D‖ ≤ D
  step : ∀ a ∈ ball (0:ℂ) ρ, twist (F a) (turn a) (Y a l) = Y a r

def atTime (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (k : ℕ) (a : ℂ) :=
  (twist (F a) (turn a))^[k] (X a)

def mismatch (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (Y : ℂ → ℝ → ℂ) (k : ℕ) (t : ℝ) (a : ℂ) :=
  defect (F a) a (X a) (Y a t) k

def equation (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (Y : ℂ → ℝ → ℂ) (e : ℂ)
    (k : ℕ) (t : ℝ) (s : ℂ) := mismatch F X Y k t (detune e k s)

theorem Marks.orbit (h : Marks K D ρ J l r F X Y) (ha : a ∈ ball (0:ℂ) ρ)
    (hd : ∀ i < k, ‖atTime F X i a‖ < radius) : AnalyticAt ℂ (atTime F X k) a := by
  induction k with
  | zero => exact h.start _ ha
  | succ k ih =>
    have ht := ih (fun i hi => hd i (by omega))
    have hg := (turn_jet.1 a trivial).mul ht
    have hh : turn a * atTime F X k a ∈ ball (0:ℂ) (2*radius) := by
      rw [mem_ball_zero_iff,norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h.rotates _ ha) (norm_nonneg _))
        (mul_lt_mul_of_pos_left (hd k (by omega)) (by norm_num))
    have he := (h.regular _ (show (a,turn a*atTime F X k a) ∈ _ from ⟨ha,hh⟩)).comp
      (f := fun u => (u,turn u*atTime F X k u)) (analyticAt_id.prod hg)
    exact he.congr (Eventually.of_forall fun u => by simp [atTime,twist,iterate_succ_apply'])

end LeanLibrary.MovingFlightMarks
