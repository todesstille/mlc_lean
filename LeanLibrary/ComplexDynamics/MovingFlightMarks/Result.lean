module

public import LeanLibrary.ComplexDynamics.MovingFlightMarks.Glue

/-! MovingFlightMarks — Result. -/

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

def arrives (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (Y : ℂ → ℝ → ℂ)
    (a : ℂ) (k : ℕ) (t : ℝ) : Prop :=
  (∀ i ≤ k, atTime F X i a ≠ 0 ∧ ‖atTime F X i a‖ < radius) ∧ atTime F X k a = Y a t

structure Route (N : ℕ) (J : Set ℝ)
    (F : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (Y : ℂ → ℝ → ℂ) (A : Set ℂ) : Prop where
  joins : IsPreconnected A
  tip : 0 ∈ closure A
  small : ∀ a ∈ A, ‖a‖ < (N:ℝ)⁻¹
  targets : ∀ a ∈ A, ∃ k ≥ N, ∃ t ∈ J, arrives F X Y a k t
  initial : ∀ t ∈ J, ∃ a ∈ A, arrives F X Y a N t

theorem Marks.route (h : Marks K D ρ J l r F X Y) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) :
    Route N J F X Y (family D e N J (equation F X Y e)) := by
  have hh := h.chain b he
  have ha (k : ℕ) (hk : N ≤ k) (t : ℝ) (ht : t ∈ J) :
      arrives F X Y (sol D e (equation F X Y e) k t) k t := by
    obtain ⟨hs,hz⟩ := (hh.estimates k hk).read ht
    exact ⟨(h.passage b he hk hs ht).1,(hit (h.base _ (b.offset he hk hs))).mp hz⟩
  refine ⟨hh.joins e,hh.accumulates he,fun _ hz => hh.size he hz,?_,?_⟩
  · intro a ha'
    obtain ⟨k,hk,t,ht,rfl⟩ := mem_family.mp ha'
    exact ⟨k,hk,t,ht,ha k hk t ht⟩
  exact fun t ht => ⟨_,mem_family.mpr ⟨N,le_rfl,t,ht,rfl⟩,ha N le_rfl t ht⟩

/-- Two actual families of complete orbits on opposite sides, with
the same initial length N and the same terminal targets. -/
theorem both (h : Marks K D ρ J l r F X Y) (b : Start B K D ρ N) :
    ∃ A A', Disjoint A A' ∧ Route N J F X Y A ∧ Route N J F X Y A' :=
  ⟨_,_,FlightSelection.separate (h.chain b (Or.inl rfl)) (h.chain b (Or.inr rfl)),
    h.route b (Or.inl rfl),h.route b (Or.inr rfl)⟩

end LeanLibrary.MovingFlightMarks
