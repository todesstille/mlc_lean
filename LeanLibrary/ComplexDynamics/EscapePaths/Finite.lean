module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseJoin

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

def Turns (F : ℂ → ℂ) (D : Set ℂ) (b : J → ℂ) : Prop :=
  ∀ {k a}, turn a ∈ Fiber F D (target (b 0)) (k+1) →
    ∃ w c X, TurnChoice F D k b a w c X

theorem Support.reduce_boundary (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : BoundaryLoop D b) (ht : Turns F D b)
    (ha : turn a ∈ Fiber F D (target (b 0)) k) :
    Link G E W k 0 a (-(b 0)) := by
  induction k generalizing a with
  | zero => exact h.base_join_boundary s p ha.2 rfl
  | succ k ih =>
    obtain ⟨_,_,_,hc⟩ := ht ha
    obtain ⟨z,hz,hl⟩ := hc.descend s d h
    exact hl.trans (ih hz)

theorem Support.reduce (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : Loop D b) (ht : Turns F D b)
    (ha : turn a ∈ Fiber F D (target (b 0)) k) :
    Link G E W k 0 a (-(b 0)) :=
  h.reduce_boundary s d p.boundary ht ha

/-- Finite part of the two arms. The input lengths and logarithms
are independent. The connecting compact set is fixed before the
perturbation index and both incoming endpoints are preserved exactly. -/
theorem Support.connect (h : Support F D G E b W) (s : Sheet F D) (d : DisksAt F D 1)
    (p : Loop D b) (ht : Turns F D b)
    (ha : turn a ∈ Fiber F D (target (b 0)) i)
    (hw : turn w ∈ Fiber F D (target (b 0)) j) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ {x y : ℕ → ℂ},
      Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 w) →
      (∀ᶠ n in atTop, moved G i n (x n) = W n 0 (x n)) →
      (∀ᶠ n in atTop, moved G j n (y n) = W n 0 (y n)) →
      ∀ᶠ n in atTop, JoinedIn (K ∩ escaping E n) (x n) (y n) := by
  obtain ⟨K,x,y,hk,hx,hy,h₀⟩ := (h.reduce s d p ht ha).trans (h.reduce s d p ht hw).symm
  refine ⟨K,hk,?_⟩
  intro u v hu hv he hf
  filter_upwards [h₀,hx.exact hu he,hy.exact hv hf] with n hn hm hh
  rwa [hm,hh]

theorem first_connect (p : Loop lowerDomain b) (h : Support lower lowerDomain G E b W)
    (ha : turn a ∈ Fiber lower lowerDomain (target (b 0)) i)
    (hw : turn w ∈ Fiber lower lowerDomain (target (b 0)) j) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ {x y : ℕ → ℂ},
      Tendsto x atTop (𝓝 a) → Tendsto y atTop (𝓝 w) →
      (∀ᶠ n in atTop, moved G i n (x n) = W n 0 (x n)) →
      (∀ᶠ n in atTop, moved G j n (y n) = W n 0 (y n)) →
      ∀ᶠ n in atTop, JoinedIn (K ∩ escaping E n) (x n) (y n) :=
  h.connect lower_sheet lower_disks p (fun ha => first_turns p ha) ha hw

end LeanLibrary.EscapePaths
