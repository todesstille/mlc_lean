module

public import LeanLibrary.ComplexDynamics.EscapePaths.ParentSurface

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


/-- Analytic data for the unperturbed construction. No boundary
regularity of the immediate basin is used. -/
structure PassageCharts (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ) (A : ℂ)
    : Prop extends AbelPair F D Y U L where
  cover : RegularCover F D
  fixed : F 0 = 0
  marked : F 1 = U 1
  inj : InjOn U inlet
  omits : ∀ z ∈ inlet, U z ≠ 0
  incoming : AnalyticOnNhd ℂ U inlet
  univalent : InjOn Y (outlet L)
  outgoing : AnalyticOnNhd ℂ Y (outlet L)
  sector : OutSector F Y (outlet L) A
  drift : Drift F A
  back : ∀ w, Tendsto (fun n : ℕ => Y (w-n)) atTop (𝓝 0)

def post (F : ℂ → ℂ) := insert (0:ℂ) (range (fun n : ℕ => F^[n] 1))

theorem off_post : (post F)ᶜ ⊆ regular_values :=
  fun _ hz => ⟨fun h => hz (Or.inl h),fun h => hz (Or.inr ⟨0,h.symm⟩)⟩

theorem post_forward (h : F 0 = 0) : MapsTo F (post F) (post F) := by
  rintro _ (rfl|⟨n,rfl⟩)
  · exact Or.inl h
  exact Or.inr ⟨n+1,iterate_succ_apply' ..⟩

theorem inlet_succ (hz : z ∈ inlet) (i : ℕ) : z+i ∈ inlet := by
  change 0 < (z+i).re
  rw [add_re,natCast_re]
  exact add_pos_of_pos_of_nonneg hz (by positivity)

theorem PassageCharts.post_mark (h : PassageCharts F D Y U L A₀)
    (n : ℕ) (hn : 0 < n) : F^[n] 1 = U n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl|hn
    · simpa using h.marked
    have hu : (n:ℂ) ∈ inlet := by change 0 < (n:ℂ).re; rw [natCast_re]; positivity
    rw [iterate_succ_apply',ih (Nat.pos_of_ne_zero hn),h.end_eq _ hu,Nat.cast_succ]

theorem PassageCharts.forbidden (h : PassageCharts F D Y U L A₀)
    (hz : z ∈ inlet) (hn : ∀ n : ℕ, z ≠ n) : U z ∈ (post F)ᶜ := by
  rintro (he|⟨n,he⟩)
  · exact h.omits _ hz he
  have hh : U (z+1) = U ((n+1:ℕ):ℂ) := by
    rw [← h.end_eq _ hz,← he,← iterate_succ_apply' F n 1,h.post_mark _ (Nat.succ_pos _)]
  have heq := h.inj (show z+1 ∈ inlet from by simpa using inlet_succ hz 1)
    (show ((n+1:ℕ):ℂ) ∈ inlet by change 0 < ((n+1:ℕ):ℂ).re; rw [natCast_re]; positivity) hh
  rw [Nat.cast_succ] at heq
  exact hn n (add_right_cancel heq)

end LeanLibrary.EscapePaths
