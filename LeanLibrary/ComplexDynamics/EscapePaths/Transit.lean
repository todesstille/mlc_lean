module

public import LeanLibrary.ComplexDynamics.EscapePaths.ArmStep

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

/-- Reading with the extra uniformity near zero required during the
unbounded passage. It is local in phase, including the integer itself. -/
def DeepRead (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) (a : ℂ) : Prop :=
  ∀ M ⊆ D, IsCompact M → ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a, ∀ z ∈ M,
    z ≠ 0 → G p.1 (p.2,z) ≠ 0 → (z ∈ E p.1 p.2 ↔ G p.1 (p.2,z) ∈ E p.1 p.2)

/-- The ordinary passage before its last value, including intermediate
times with unbounded distances to both ends. -/
def InTransit (a : ℂ) (V D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ M ⊆ D, IsCompact M ∧
    ∀ᶠ p : ℕ × ℕ in atTop, ∀ z ∈ K, ∀ i < p.2,
      moved G i p.1 (tune a p.2 z) ∈ M ∧ moved G i p.1 (tune a p.2 z) ≠ 0

def frozen (G : ℕ → ℂ × ℂ → ℂ) (n : ℕ) (u : ℂ) (z : ℂ) := G n (u,z)

theorem moved_add (G : ℕ → ℂ × ℂ → ℂ) (k l n : ℕ) (u : ℂ) :
    moved G (k+l) n u = (frozen G n u)^[l] (moved G k n u) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ,iterate_succ_apply']
    change G n (u,moved G (k+l) n u) = _
    rw [ih]; rfl

/-- Short return from the second endpoint of A to the support.
Here l is one less than the number of steps from the first endpoint. -/
structure ReturnTo (a : ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (C W : ℕ → J → ℂ → ℂ) (l : ℕ) : Prop where
  step : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
    C p.1 1 p.2 = G p.1 (p.2,C p.1 0 p.2)
  out : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
    ∀ t, C p.1 t p.2 ≠ 0 ∧ C p.1 t p.2 ∈ E p.1 p.2
  hit : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
    (frozen G p.1 p.2)^[l] (C p.1 1 p.2) = W p.1 0 p.2
  before : ∃ M ⊆ D, IsCompact M ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
    ∀ i < l, (frozen G p.1 p.2)^[i] (C p.1 1 p.2) ∈ M

theorem read_many (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (h : ∀ z ∈ M, z ≠ 0 → G n (u,z) ≠ 0 → (z ∈ E n u ↔ G n (u,z) ∈ E n u))
    (hm : ∀ i < k, moved G i n u ∈ M ∧ moved G i n u ≠ 0)
    (ht : moved G k n u ≠ 0) : turn u ∈ E n u ↔ moved G k n u ∈ E n u := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    obtain ⟨hb,hn⟩ := hm k (Nat.lt_succ_self _)
    exact (ih (fun _ hi => hm _ (Nat.lt_succ_of_lt hi)) hn).trans (h _ hb hn ht)

end LeanLibrary.EscapePaths
