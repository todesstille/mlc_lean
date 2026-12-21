module

public import LeanLibrary.ComplexDynamics.ScaledHornProjection.Ports

/-! ScaledHornProjection — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ScaledHornProjection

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

variable {i k N : ℕ} {t₀ t₁ B : ℝ}

def crosses (G : ℂ → ℂ → ℂ) (u x y : ℂ) (k : ℕ) :=
  (∀ i ≤ k, (horn G u)^[i] x ≠ 0 ∧ (horn G u)^[i] x ∈ ball (0:ℂ) (3/2)) ∧
  (horn G u)^[k] x = y

theorem crossing (h : arrives (base G) (scaled X) (scaledEnd H) a₁ k t) :
    crosses G (phaseOf a₁) (X (phaseOf a₁)) (H (phaseOf a₁) t) k := by
  constructor
  · intro i hi
    obtain ⟨hn,hs⟩ := h.1 i hi
    rw [physical_time] at hn hs
    rw [norm_mul,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue],
      LeanLibrary.QuantitativeInverse.radius] at hs
    exact ⟨right_ne_zero_of_mul hn,mem_ball_zero_iff.mpr (by linarith)⟩
  have he := h.2
  rw [physical_time,scaledEnd] at he
  exact mul_left_cancel₀ cv_ne he

structure Passage (N : ℕ) (J : Set ℝ)
    (G : ℂ → ℂ → ℂ) (X : ℂ → ℂ) (H : ℂ → ℝ → ℂ) (S : Set ℂ) : Prop where
  joins : IsPreconnected S
  tip : -1 ∈ closure S
  small : S ⊆ ball (-1:ℂ) (N:ℝ)⁻¹
  targets : ∀ u ∈ S, ∃ k ≥ N, ∃ t ∈ J, crosses G u (X u) (H u t) k
  initial : ∀ t ∈ J, ∃ u ∈ S, crosses G u (X u) (H u t) N

theorem passage {A : Set ℂ} (h : Route N J (base G) (scaled X) (scaledEnd H) A) :
    Passage N J G X H (phaseOf '' A) := by
  have hc : Continuous phaseOf := continuous_const.add continuous_id
  refine ⟨h.joins.image _ hc.continuousOn,?_,?_,?_,?_⟩
  · simpa [phaseOf] using image_closure_subset_closure_image hc
      (show phaseOf 0 ∈ phaseOf '' closure A from ⟨0,h.tip,rfl⟩)
  · rintro _ ⟨a,ha,rfl⟩
    exact centered.mpr (mem_ball_zero_iff.mpr (h.small _ ha))
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨k,hk,t,ht,hg⟩ := h.targets a ha
    exact ⟨k,hk,t,ht,crossing hg⟩
  intro t ht
  obtain ⟨a,ha,hg⟩ := h.initial t ht
  exact ⟨_,⟨a,ha,rfl⟩,crossing hg⟩

theorem passages (h : Ports K D ρ J t₀ t₁ G X H) (d : Data n l C δ Y G) (hr : ρ ≤ δ)
    (b : Start B K D ρ N) :
    ∃ S T, Disjoint S T ∧ Passage N J G X H S ∧ Passage N J G X H T := by
  obtain ⟨A,A',hd,ha,hb⟩ := MovingFlightMarks.both (h.markings d hr) b
  refine ⟨_,_,?_,passage ha,passage hb⟩
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have : v = u := add_left_cancel he
  exact disjoint_left.mp hd hu (this ▸ hv)

end LeanLibrary.ScaledHornProjection
