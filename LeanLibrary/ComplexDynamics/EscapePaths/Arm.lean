module

public import LeanLibrary.ComplexDynamics.EscapePaths.Finite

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

/-- The part of an arm away from its root. Only one extra point
is allowed in the closure. -/
structure Arm (S : Set ℂ) (a w : ℂ) (R : ℝ) : Prop where
  conn : IsPreconnected S
  root : a ∈ closure S
  endpt : w ∈ S
  bd : ∀ z ∈ S, ‖z‖ ≤ R
  ends : ∀ z ∈ closure S, z ∈ S ∨ z = a

theorem chain_connected (h : ∀ n, Continuous (uₙ n))
    (he : ∀ n, uₙ n 0 = uₙ (n+1) 1) : IsPreconnected (⋃ n, range (uₙ n)) := by
  let S := ⋃ n, range (uₙ n)
  have hh (n : ℕ) : range (uₙ n) ⊆ S := fun _ hz => mem_iUnion.mpr ⟨n,hz⟩
  have ha (n : ℕ) : range (uₙ n) ⊆ connectedComponentIn S (uₙ 0 1) := by
    induction n with
    | zero =>
      exact (isPreconnected_range (h 0)).subset_connectedComponentIn (mem_range_self 1) (hh 0)
    | succ n ih =>
      rw [connectedComponentIn_eq (ih (mem_range_self 0)),he]
      exact (isPreconnected_range (h _)).subset_connectedComponentIn (mem_range_self 1) (hh _)
  have heq : S = connectedComponentIn S (uₙ 0 1) :=
    Subset.antisymm (iUnion_subset ha) (connectedComponentIn_subset _ _)
  change IsPreconnected S
  rw [heq]; exact isPreconnected_connectedComponentIn

theorem chain_arm (h : ∀ n, Continuous (uₙ n)) (he : ∀ n, uₙ n 0 = uₙ (n+1) 1)
    (hb : ∀ n t, ‖uₙ n t‖ ≤ R)
    (hl : TendstoUniformly uₙ (fun _ => a) atTop) :
    Arm (⋃ n, range (uₙ n)) a (uₙ 0 1) R := by
  refine ⟨chain_connected h he,?_,mem_iUnion.mpr ⟨0,mem_range_self 1⟩,?_,?_⟩
  · exact mem_closure_of_tendsto (hl.tendsto_at 0)
      (Eventually.of_forall fun n => mem_iUnion.mpr ⟨n,mem_range_self _⟩)
  · intro z hz
    obtain ⟨n,t,rfl⟩ := mem_iUnion.mp hz
    exact hb n t
  · intro z hz
    by_cases hn : z = a
    · exact Or.inr hn
    have hu := half_pos (dist_pos.mpr hn)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hl _ hu)
    have hc := (finite_Iio N).isCompact_biUnion (f := fun i => range (uₙ i))
      (fun i _ => isCompact_range (h i))
    have hh : (⋃ i, range (uₙ i)) ⊆ (⋃ i ∈ Iio N, range (uₙ i)) ∪
        closedBall a (dist z a/2) := by
      intro w hw
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hw
      rcases lt_or_ge i N with hi|hi
      · exact Or.inl (mem_iUnion₂.mpr ⟨i,hi,mem_range_self t⟩)
      · exact Or.inr (mem_closedBall.mpr ((dist_comm _ _).trans_le (hN i hi t).le))
    have H := closure_minimal hh (hc.isClosed.union isClosed_closedBall) hz
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp (H.resolve_right (fun h => by
      linarith [mem_closedBall.mp h]))
    exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)

end LeanLibrary.EscapePaths
