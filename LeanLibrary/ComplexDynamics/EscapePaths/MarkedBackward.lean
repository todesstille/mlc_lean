module

public import LeanLibrary.ComplexDynamics.EscapePaths.FreeSector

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


theorem Backward.with_history (h : Backward F D ξ) (h₀ : ξ 0 = v)
    (hh : History F D v p k) :
    ∃ η, Backward F D η ∧ η 0 = p ∧ ∀ n : ℕ, η (k+n) = ξ n := by
  let η (i : ℕ) := if i < k then F^[k-i] v else ξ (i-k)
  have he (i : ℕ) (hi : i ≤ k) : η i = F^[k-i] v := by
    rcases hi.eq_or_lt with rfl|hl
    · simp [η,h₀]
    exact ite_eq_left hl
  have ha (i : ℕ) (hi : k ≤ i) : η i = ξ (i-k) := ite_eq_right (not_lt.mpr hi)
  refine ⟨η,⟨?_,?_⟩,by rw [he 0 (Nat.zero_le _),Nat.sub_zero,hh.value],?_⟩
  · intro i
    rcases lt_or_ge i k with hl|hl
    · rw [he _ hl]
      exact hh.inside _ (by omega)
    rw [ha _ (by omega),show i+1-k = i-k+1 by omega]
    exact h.inside _
  · intro i
    rcases lt_or_ge i k with hl|hl
    · rw [he _ hl,he _ hl.le,← iterate_succ_apply' F _ v,
        show (k-i.succ).succ = k-i by omega]
    rw [ha _ (by omega),ha _ hl,show i+1-k = i-k+1 by omega,h.step]
  intro n
  rw [ha _ (by omega),Nat.add_sub_cancel_left]

theorem outlet_sub (hw : w ∈ outlet L) (i : ℕ) : w-i ∈ outlet L := by
  change (w-i).re < L
  rw [sub_re,natCast_re]
  exact (sub_le_self _ (by positivity)).trans_lt hw

theorem PassageCharts.backward (h : PassageCharts F D Y U L A₀) (hw : w ∈ outlet L) :
    Backward F D (fun n : ℕ => Y (w-n)) := by
  refine ⟨fun n => h.left (outlet_sub hw _),?_⟩
  intro n
  have he : w-↑(n+1:ℕ)+1 = w-n := by push_cast; ring
  exact (h.start _ (outlet_sub hw _) (he.symm ▸ outlet_sub hw n)).trans (congrArg Y he)

theorem PassageCharts.future (h : PassageCharts F D Y U L A₀) (hz : z ∈ inlet)
    (i : ℕ) : History F D (U z) (U (z+i)) i := by
  induction i with
  | zero => exact ⟨by simp,by simp⟩
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact ih.snoc (h.right (inlet_succ hz _)) (h.end_eq _ (inlet_succ hz _))

end LeanLibrary.EscapePaths
