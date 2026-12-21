module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClockSide

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}


theorem LogSheet.translate (h : LogSheet X V g s η₀ r) (hs : s = 1 ∨ s = -1) (m : ℤ) :
    LogSheet X V (fun t => g (t+m)) s η₀ r := by
  obtain ⟨δ,hδ,hl⟩ := h.away
  refine ⟨h.sign,h.nonneg,fun t ht =>
    (h.hol _ ((side_shift h.sign t m).mpr ht)).comp (f := fun t : ℂ => t+m)
      (analyticAt_id.fun_add analyticAt_const),
    fun t ht => h.inside ((side_shift h.sign t m).mpr ht),?_,
    δ,hδ,fun t ht => hl _ ((side_shift h.sign t m).mpr ht)⟩
  intro t ht
  rw [h.right _ ((side_shift h.sign t m).mpr ht)]
  rcases hs with rfl|rfl
  · simp [target_shift]
  rw [neg_one_mul,neg_one_mul,neg_add,← Int.cast_neg,target_shift]

def quadrant (η₀ : ℂ) (r : ℝ) := inlet ∩ side η₀ r

theorem quadrant_convex (η₀ : ℂ) (r : ℝ) : Convex ℝ (quadrant η₀ r) :=
  (far_convex 0).inter (side_convex _ _)

theorem quadrant_one (h : η₀ = 1 ∨ η₀ = -1) (hu : u ∈ quadrant η₀ r) :
    u+1 ∈ quadrant η₀ r :=
  ⟨by simpa using inlet_succ hu.1 1,side_one h hu.2⟩

theorem segment_compact (u p : ℂ) : IsCompact (segment ℝ u p) := by
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment u p).continuous

theorem Port.clock_tower (h : Port F D Y U L s c A₀ X)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    ∃ m : ℤ, ∃ u w k T, MarkedTower F D Y U L (quadrant η₀ r) T u w k ∧
      g (u+m) = target (s*w+c) ∧ ∃ n : ℕ, T (n+1) (u+1) ≠ T n u := by
  obtain ⟨z,hz,hb⟩ := hg.small_segment h.sheet.bd
  have he := h.read (hg.inside hz) (by rw [hg.right z hz]; exact Complex.exp_ne_zero _)
  rw [hg.right _ hz] at he
  obtain ⟨w,hw,u,hu,k,hi,hh,ht⟩ := he
  obtain ⟨i,hi'⟩ := target_diff ht
  obtain ⟨m,hm⟩ : ∃ m : ℤ, z = u+m := by
    rcases h.sign with hs|hs
    · simp only [hs,one_mul] at hi'
      exact ⟨i,hi'⟩
    simp only [hs,neg_one_mul] at hi'
    exact ⟨-i,by rw [Int.cast_neg]; linear_combination -hi'⟩
  subst z
  have hq : u ∈ quadrant η₀ r := ⟨hu,(side_shift hg.sign u m).mp hz⟩
  have hr (t) (ht : t ∈ quadrant η₀ r) :=
    side_regular h.sign hg.sign hg.nonneg ht.2
  obtain ⟨T,hT⟩ := h.charts.tower (inlet_open.inter (side_open _ _)) (quadrant_convex _ _)
    inter_subset_left (fun _ hx => unmarked_inlet h.sign (hr _ hx)) hq hw hh
  have hc := (quadrant_convex _ _).segment_subset hq (quadrant_one hg.sign hq)
  have hl := hg.translate h.sign m
  have hs : segment ℝ u (u+1) ⊆ side η₀ r := hc.trans inter_subset_right
  refine ⟨m,u,w,k,T,hT,hi,hT.breaks h (segment_compact u (u+1)) hc
    (convex_segment _ _).isPreconnected (left_mem_segment ..) (right_mem_segment ..)
    (hl.hol.continuousOn.mono hs) (hl.inside.mono_left hs) (fun _ ht => hl.right _ (hs ht))
    hi (fun _ ht => hr _ (hc ht)) ?_⟩
  intro t ht
  apply hb
  rw [mem_closedBall,dist_add_right]
  exact (convex_closedBall u 1).segment_subset (mem_closedBall_self zero_le_one)
    (by simp) ht

end LeanLibrary.EscapePaths
