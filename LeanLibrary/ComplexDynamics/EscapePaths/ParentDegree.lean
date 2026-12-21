module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedClosure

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


theorem History.regular_planar (h : History F D v p k) (s : Planar F D) (hp : p ≠ 0)
    (hi : ∀ i < k, F^[i+1] v ≠ 1) : deriv (F^[k]) v ≠ 0 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hn : F v ≠ 0 := by
      intro he
      apply hp
      rw [← h.drop.value,he]
      exact iterate_fixed s.fixed k
    have hh := ih h.drop (by
      intro i hi'
      rw [← iterate_succ_apply]
      exact hi _ (by omega))
    have hr := s.derivative h.start ⟨hn,hi 0 (Nat.succ_pos k)⟩
    rw [iterate_succ,((h.drop.stable s.op s.hol).1.differentiableAt.hasDerivAt.comp v
      (s.hol _ h.start).differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero hh hr

theorem History.regular (h : History F D v p k) (s : Sheet F D) (hp : p ≠ 0)
    (hi : ∀ i < k, F^[i+1] v ≠ 1) : deriv (F^[k]) v ≠ 0 :=
  History.regular_planar h s.planar hp hi

/-- Only one step of any history ending at a nonzero value can ramify.
This also covers histories starting outside the small germ disk. -/
theorem History.two_planar (h : History F D v p k) (s : Planar F D) (hp : p ≠ 0)
    (hi : Injective (fun n : ℕ => F^[n] 1))
    (ht : ∀ a ∈ D, Two F a) : Two (F^[k]) v := by
  induction k generalizing v with
  | zero => exact ⟨univ,univ_mem,fun _ _ _ _ _ _ he _ => Or.inl he⟩
  | succ k ih =>
    have hf := s.hol _ h.start
    rw [iterate_succ]
    rcases eq_or_ne (F v) 1 with he|he
    · apply (ht _ h.start).post hf.continuousAt
      apply (exists_injOn_nhds_iff_deriv_ne_zero (h.drop.stable s.op s.hol).1).mpr
      apply h.drop.regular_planar s hp
      rw [he]
      exact fun i _ hh => Nat.succ_ne_zero i (hi (show F^[i+1] 1 = F^[0] 1 from hh))
    have hn : F v ≠ 0 := by
      intro he'
      apply hp
      rw [← h.drop.value,he']
      exact iterate_fixed s.fixed k
    exact (ih h.drop).pre hf.continuousAt
      ((exists_injOn_nhds_iff_deriv_ne_zero hf).mpr (s.derivative h.start ⟨hn,he⟩))

theorem History.two (h : History F D v p k) (s : Sheet F D) (hp : p ≠ 0)
    (hi : Injective (fun n : ℕ => F^[n] 1))
    (ht : ∀ a ∈ D, Two F a) : Two (F^[k]) v :=
  History.two_planar h s.planar hp hi ht

end LeanLibrary.EscapePaths
