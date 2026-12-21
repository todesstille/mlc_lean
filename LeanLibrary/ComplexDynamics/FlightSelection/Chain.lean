module

public import LeanLibrary.ComplexDynamics.FlightSelection.Orientation

/-! FlightSelection — Chain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightSelection

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.MovingPhase LeanLibrary.TurnQuotient
variable {s z e : ℂ} {a b t : ℝ} {J : Set ℝ} {F : ℝ → ℂ → ℂ}

variable {G : ℕ → ℝ → ℂ → ℂ} {N : ℕ}

structure Chain (D : ℝ) (N : ℕ) (J : Set ℝ) (a b : ℝ) (G : ℕ → ℝ → ℂ → ℂ) : Prop where
  large : 8 ≤ D
  start : 0 < N
  connected : IsPreconnected J
  first : a ∈ J
  last : b ∈ J
  estimates : ∀ k ≥ N, Estimate D J (G k)
  step : ∀ k ≥ N, ∀ s ∈ disc D, s+1 ∈ disc D → G k a s = 0 → G (k+1) b (s+1) = 0

def sol (D : ℝ) (e : ℂ) (G : ℕ → ℝ → ℂ → ℂ) (k : ℕ) (t : ℝ) :=
  detune e k (root D (G k) t)

def family (D : ℝ) (e : ℂ) (N : ℕ) (J : Set ℝ) (G : ℕ → ℝ → ℂ → ℂ) :=
  ⋃ i : ℕ, sol D e G (N+i) '' J

theorem mem_family :
    z ∈ family D e N J G ↔ ∃ k ≥ N, ∃ t ∈ J, sol D e G k t = z := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨N+i,by omega,hi⟩
  rintro ⟨k,hk,h⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact mem_iUnion.mpr ⟨i,h⟩

theorem Chain.adjacent (h : Chain D N J a b G) (hk : N ≤ k) (e : ℂ) :
    sol D e G k a = sol D e G (k+1) b := by
  have hh := h.estimates k hk
  have ht := hh.read h.first
  have hr : root D (G k) a + 1 ∈ disc D := by
    rw [disc_iff,add_right_comm]
    exact (norm_add_le _ _).trans (by rw [norm_one];linarith [hh.tight h.first,h.large])
  have he := h.step k hk _ ht.1 hr ht.2
  have hv := h.estimates (k+1) (by omega)
  rw [sol,sol,(hv.solves h.last).unique (hv.read h.last) ⟨hr,he⟩,glue_offset]

theorem Chain.joins (h : Chain D N J a b G) (e : ℂ) :
    IsPreconnected (family D e N J G) := by
  refine IsPreconnected.iUnion_of_chain ?_ ?_
  · intro i
    have hh := h.estimates (N+i) (by omega)
    apply h.connected.image
    intro t ht
    exact ((regular hh.pos (hh.read ht).1 (N+i) e).continuousAt.comp_continuousWithinAt
      (hh.continuous _ ht))
  intro i
  rw [Order.succ_eq_add_one,← add_assoc]
  exact ⟨_,⟨a,h.first,rfl⟩,⟨b,h.last,(h.adjacent (by omega : N ≤ N+i) e).symm⟩⟩

end LeanLibrary.FlightSelection
