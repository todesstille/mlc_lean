module

public import LeanLibrary.ComplexDynamics.EscapePaths.BackwardTime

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

theorem uniform_drift {T : ℕ → ℂ → ℂ} (hc : ∀ n, ContinuousOn (T n) M)
    (hM : IsCompact M) (he : 0 < ε)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ z ∈ M, ‖T (n+1) z - T n z - 1‖ ≤ ε/2) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ M, ‖T n z - n‖ ≤ ε*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  obtain ⟨B,hB⟩ := hM.exists_bound_of_continuousOn
    ((hc N).sub (continuousOn_const (c := (N:ℂ))))
  have hb (n : ℕ) (hn : N ≤ n) (z : ℂ) (hz : z ∈ M) :
      ‖T n z - n‖ ≤ B + ε/2*n := by
    induction n, hn using Nat.le_induction with
    | base => exact (hB z hz).trans (le_add_of_nonneg_right (by positivity))
    | succ n hn ih =>
      rw [Nat.cast_succ,Nat.cast_succ,
        show T (n+1) z - (n+1:ℂ) = T n z - n + (T (n+1) z - T n z - 1) by abel]
      exact (norm_add_le _ _).trans (by linarith [hN n hn z hz])
  filter_upwards [eventually_ge_atTop N,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (B/(ε/2)))] with n hn hm z hz
  linarith [hb n hn z hz,(div_le_iff₀ (half_pos he)).mp hm]

/-- Every compact piece of the lifted path enters arbitrarily narrow
repelling sectors at the same asymptotic speed as its initial point. -/
theorem Branches.sector {A : ℂ} (h : Branches F D Kᶜ (outer K u) target gₙ)
    (d : Cut K) (ha : Drift F A) (hu : u ∈ outer K u)
    (hl : Tendsto (fun n => gₙ n u) atTop (𝓝 0)) (hm : M ⊆ outer K u) (hc : IsCompact M)
    (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ M, ‖reverseTime A (gₙ n z) - n‖ ≤ ε*n := by
  refine uniform_drift (T := fun n z => reverseTime A (gₙ n z)) ?_ hc he
    (h.time_step d ha hm (h.collapse d hu hl hm hc) (half_pos he))
  intro n
  exact (continuousOn_const.mul ((h.analytic n).continuousOn.mono hm)).inv₀
    (fun z hz => mul_ne_zero ha.1 (fun h₀ => h.avoids n (hm hz) (h₀.symm ▸ d.zero)))

end LeanLibrary.EscapePaths
