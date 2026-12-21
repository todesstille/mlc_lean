module

public import LeanLibrary.ComplexDynamics.EscapePaths.Transit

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

structure Piece (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (C W : ℕ → J → ℂ → ℂ) (a : ℂ) (b : J → ℂ) (r : ℝ)
    (l n k : ℕ) (M : Set ℂ) (f : J → ℂ) : Prop where
  route : Route (rootEquation G C a n k) b r f
  cont : Continuous (sample a k f)
  bd : ∀ t, ‖sample a k f t‖ ≤ ‖a‖+1
  next : ∀ g, Route (rootEquation G C a n (k+1)) b r g → sample a k f 0 = sample a (k+1) g 1
  out : ∀ t, sample a k f t ∈ escaping E n
  hit : moved G (k+l) n (sample a k f 1) = W n 0 (sample a k f 1)
  active : ∀ i < k+l, moved G i n (sample a k f 1) ∈ M

theorem PassageLimit.pieces (h : PassageLimit a U V G) (ho : Outgoing a U b C)
    (hi : InTransit a V D G) (hd : DeepRead D G E a) (hr : ReturnTo a D G E C W l)
    (hw : Window U V (range b) r δ) :
    ∃ M ⊆ D, IsCompact M ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      ∃ f, Piece G E C W a b r l n k M f := by
  have hc := disks_compact ho.cont r
  have hv : disks b r ⊆ V := by
    intro z hz
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    exact hw.fits _ (mem_range_self t) ht
  obtain ⟨K,hK,hcK,hh⟩ := hi _ hv hc
  obtain ⟨M,hM,hcM,hb⟩ := hr.before
  refine ⟨K ∪ M,union_subset hK hM,hcK.union hcM,(eventually_atTop_prod_self' (p := fun p : ℕ × ℕ =>
    ∃ f, Piece G E C W a b r l p.1 p.2 (K ∪ M) f)).mp ?_⟩
  filter_upwards [h.tail ho hw hr.step,hh,tune_event (hd _ hK hcK) hc,
    tune_event hr.out hc,tune_event hr.hit hc,tune_event hb hc] with p hp ht hm hu he hb'
  obtain ⟨f,hf,hc',h₀,h₁⟩ := hp
  refine ⟨f,hf,hc',h₀,h₁,?_,?_,?_⟩
  · intro t
    obtain ⟨hn,hs⟩ := hu _ (hf.mem t) t
    have H := hf.read t
    exact (read_many G E (hm _ (hf.mem t)) (ht _ (hf.mem t)) (H.symm ▸ hn)).mpr
      (H.symm ▸ hs)
  · rw [moved_add,hf.read]
    exact he _ (hf.mem 1)
  · intro i hi'
    rcases lt_or_ge i p.2 with hl|hl
    · exact Or.inl (ht _ (hf.mem 1) i hl).1
    · right
      rw [← Nat.add_sub_of_le hl,moved_add,hf.read]
      exact hb' _ (hf.mem 1) _ (by omega)

end LeanLibrary.EscapePaths
