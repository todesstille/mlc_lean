module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClockTower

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


/-- The selected inverse of the next incoming value, different from
the ordinary inverse U. No degree assumption on a basin is made. -/
structure OtherBranch (F : ℂ → ℂ) (D : Set ℂ) (U A : ℂ → ℂ)
    (η₀ : ℂ) (r : ℝ) : Prop where
  sign : η₀ = 1 ∨ η₀ = -1
  nonneg : 0 ≤ r
  hol : AnalyticOnNhd ℂ A (quadrant η₀ r)
  inside : MapsTo A (quadrant η₀ r) D
  value : ∀ t ∈ quadrant η₀ r, F (A t) = U (t+1)
  other : ∀ t ∈ quadrant η₀ r, A t ≠ U t

def comesFrom (F : ℂ → ℂ) (D : Set ℂ) (Y : ℂ → ℂ) (L : ℝ) (s c v p : ℂ) : Prop :=
  ∃ w ∈ outlet L, v = target (s*w+c) ∧ ∃ k, History F D (Y w) p k

theorem MarkedTower.truncate (h : MarkedTower F D Y U L (quadrant η₀ r) gₙ u w k)
    (d : Port F D Y U L s c A₀ X)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r)
    (hi : g u = target (s*w+c)) (hp : p ∈ quadrant η₀ r) (j : ℕ) :
    comesFrom F D Y L s c (g p) (gₙ j p) := by
  have hh := (quadrant_convex _ _).segment_subset h.anchor hp
  have hs : segment ℝ u p ⊆ side η₀ r := hh.trans inter_subset_right
  have ht := h.align d (segment_compact u p) hh (convex_segment _ _).isPreconnected
    (left_mem_segment ..) (hg.hol.continuousOn.mono hs) (hg.inside.mono_left hs)
    (fun _ hx => hg.right _ (hs hx)) hi
    (fun _ hx => side_regular d.sign hg.sign hg.nonneg (hs hx))
  obtain ⟨n,⟨B,_,hB,hH⟩,hn⟩ := (ht.and (eventually_ge_atTop j)).exists
  have h₁ := hH _ (right_mem_segment ℝ u p)
  refine ⟨B p,hB (right_mem_segment ..),h₁.2.2.2,n-j,?_⟩
  rw [h₁.1]
  simpa only [Nat.add_sub_of_le hn] using h.toBranches.between hp j (n-j)

/-- Uniform choice of the change to a nonordinary inverse on the
entire quadrant. The integer in the projection is independent of t. -/
theorem Port.split_planar (h : Port F D Y U L s c A₀ X) (hs : Planar F D)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    ∃ A, OtherBranch F D U A η₀ r ∧ ∃ m : ℤ,
      ∀ t ∈ quadrant η₀ r, comesFrom F D Y L s c (g (t+m)) (A t) := by
  obtain ⟨i,u,w,k,T,hT,hi,hb⟩ := h.clock_tower hg
  obtain ⟨j,hj⟩ := hT.departure_planar h.charts hs (quadrant_convex _ _)
    (fun _ ht => quadrant_one hg.sign ht) hb
  have hadd (t) (ht : t ∈ quadrant η₀ r) : t+(j+1:ℕ) ∈ quadrant η₀ r :=
    ⟨inlet_succ ht.1 _,by simpa using
      (side_shift hg.sign t ((j+1:ℕ):ℤ)).mpr ht.2⟩
  refine ⟨fun t => T (j+1) (t+(j+1:ℕ)),⟨hg.sign,hg.nonneg,fun t ht =>
    (hT.analytic _ _ (hadd _ ht)).comp (f := fun t : ℂ => t+(j+1:ℕ))
      (analyticAt_id.fun_add analyticAt_const),
    fun _ ht => hT.inside _ (hadd _ ht),fun _ ht => (hj _ ht).1,
    fun _ ht => (hj _ ht).2⟩,((j+1:ℕ):ℤ)+i,?_⟩
  intro t ht
  rw [Int.cast_add,Int.cast_natCast,← add_assoc]
  exact hT.truncate h (hg.translate h.sign i) hi (hadd _ ht) _

theorem Port.split (h : Port F D Y U L s c A₀ X) (hs : Sheet F D)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    ∃ A, OtherBranch F D U A η₀ r ∧ ∃ m : ℤ,
      ∀ t ∈ quadrant η₀ r, comesFrom F D Y L s c (g (t+m)) (A t) :=
  Port.split_planar h hs.planar hg

end LeanLibrary.EscapePaths
