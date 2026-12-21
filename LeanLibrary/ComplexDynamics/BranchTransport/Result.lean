module

public import LeanLibrary.ComplexDynamics.BranchTransport.Nearest

/-! A single pullback rule over an entire compact part of a branched covering. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BranchTransport

open LeanLibrary.AnalyticMotion
open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- Analytic transport on the source, with critical value y fixed on the target. -/
structure Family (f : ℂ → ℂ) (S : Set ℂ) (y : ℂ) (G M : ℕ → ℂ → ℂ)
    (T : ℕ → Set ℂ) : Prop where
  domain : IsOpen S
  analytic : AnalyticOnNhd ℂ f S
  critical : ∀ z ∈ S, deriv f z = 0 → f z = y ∧ deriv (deriv f) z ≠ 0
  changes : ∀ z ∈ S, Moves M id z
  conjugate : ∀ n z, z ∈ S → M n z ∈ T n ∧ G n (M n z) = f z

variable {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}

def pull (f : ℂ → ℂ) (M F : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) := M n (regular f F n z)

theorem pull_same (n : ℕ) (he : F n (f x) = G n (f x)) :
    pull f M F n x = pull f M G n x := by rw [pull,pull,regular,regular,he]

theorem Family.lift (b : Family f S y G M T) (hx : x ∈ S)
    (h : Moves F id (f x)) (hc : ∀ᶠ n in atTop, F n y = y) :
    Moves (pull f M F) id x ∧
      ∀ᶠ p in along x, pull f M F p.1 p.2 ∈ T p.1 ∧
        G p.1 (pull f M F p.1 p.2) = F p.1 (f p.2) := by
  have H : Moves (regular f F) id x ∧
      ∀ᶠ p in along x, f (regular f F p.1 p.2) = F p.1 (f p.2) := by
    by_cases hd : deriv f x = 0
    · obtain ⟨he,ht⟩ := b.critical x hx hd
      exact vertex_move (b.analytic _ hx) hd ht h (by rw [he];exact hc)
    exact regular_move (b.analytic _ hx) hd h
  refine ⟨(b.changes _ hx).comp (f := id) H.1,?_⟩
  filter_upwards [H.1.maps (b.domain.mem_nhds hx),H.2] with p hz he
  exact ⟨(b.conjugate p.1 _ hz).1,(b.conjugate p.1 _ hz).2.trans he⟩

theorem Family.compact_lift (b : Family f S y G M T) (hk : IsCompact K) (hi : K ⊆ S)
    (h : ∀ z ∈ K, Moves F id (f z)) (hc : ∀ᶠ n in atTop, F n y = y) :
    (∀ z ∈ K, Moves (pull f M F) id z) ∧
    ∀ᶠ n in atTop, InjOn (pull f M F n) K ∧
      ∀ z ∈ K, pull f M F n z ∈ T n ∧ G n (pull f M F n z) = F n (f z) := by
  have hm := fun z (hz : z ∈ K) => b.lift (hi hz) (h z hz) hc
  have ha := fun z hz => (hm z hz).1
  refine ⟨ha,(inj_compact hk ha (injOn_id K) (by simp)).and ?_⟩
  exact compact hk (P := fun n z => pull f M F n z ∈ T n ∧ G n (pull f M F n z) = F n (f z))
    (fun z hz => (hm z hz).2)

end LeanLibrary.BranchTransport
