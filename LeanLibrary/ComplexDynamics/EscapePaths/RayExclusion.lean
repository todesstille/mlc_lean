module

public import LeanLibrary.ComplexDynamics.EscapePaths.ClockSplit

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


/-- A forward orbit with unit drift towards the left, and with linear
escape in modulus, cannot start on the positive ray at large distance. -/
theorem ray_exclusion {C : ℝ} (hC : 1 ≤ C) (x : ℕ → ℂ)
    (h₀ : 4*C < ‖x 0‖) (h₁ : ∀ n : ℕ, (n:ℝ) ≤ C * ‖x n‖)
    (h₂ : ∀ n : ℕ, ‖x n - x (n+1) - 1‖ ≤ 1/(2*C)) :
    -(x 0) ∈ slitPlane := by
  by_contra hn
  change ¬(0 < (-(x 0)).re ∨ (-(x 0)).im ≠ 0) at hn
  rw [neg_re,neg_im] at hn
  push Not at hn
  have hh : x 0 = (‖x 0‖:ℂ) := by
    have hz : (x 0).im = 0 := neg_eq_zero.mp hn.2
    have hp : 0 ≤ (x 0).re := by linarith [hn.1]
    have he : x 0 = ((x 0).re : ℂ) := by apply Complex.ext <;> simp [hz]
    exact he.trans (congrArg (fun r : ℝ => (r:ℂ)) (by rw [he,ofReal_re,norm_real,Real.norm_eq_abs,abs_of_nonneg hp]))
  have he (n : ℕ) : ‖x n - (x 0 - n)‖ ≤ n * (1/(2*C)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show x (n+1) - (x 0 - ((n+1:ℕ):ℂ)) =
        (x n - (x 0 - n)) - (x n - x (n+1) - 1) by push_cast; ring]
      apply (norm_sub_le _ _).trans
      rw [Nat.cast_succ]; linarith [h₂ n]
  let n := ⌊‖x 0‖⌋₊
  have hn' : (n:ℝ) ≤ ‖x 0‖ := Nat.floor_le (norm_nonneg _)
  have hl : ‖x 0‖ < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : ‖x 0 - n‖ < 1 := by
    calc
      _ = ‖((‖x 0‖ - (n:ℝ) : ℝ) : ℂ)‖ := by rw [ofReal_sub,ofReal_natCast,← hh]
      _ < 1 := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hn')]; linarith
  have hb : ‖x n‖ < n * (1/(2*C)) + 1 := by
    linarith [he n,norm_sub_norm_le (x n) (x 0-n)]
  have hc : 0 < C := by linarith
  have hm := (h₁ n).trans_lt (mul_lt_mul_of_pos_left hb hc)
  rw [mul_add,show C * (n * (1/(2*C))) = (n:ℝ)/2 by field_simp] at hm
  linarith

end LeanLibrary.EscapePaths
