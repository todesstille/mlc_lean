module

public import LeanLibrary.ComplexDynamics.ZeroRayTurns.Data

/-! ZeroRayTurns — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ZeroRayTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

theorem early (h : Data a G σ b C t) (hx : 0 ≤ X) (hk : X*σ ≤ K) :
    depth a (ray G X) ≤ (1+(144*(radius+1)+2*C)*(1+K))*σ := by
  let n := ⌊X⌋₊
  let Y := X-n
  have hn : (n:ℝ) ≤ X := Nat.floor_le hx
  have hy : 0 ≤ Y := sub_nonneg.mpr hn
  have hl : Y ≤ 1 := by unfold Y n; linarith [Nat.lt_floor_add_one X]
  have hs := h.win.shape.pos
  have hC := pos_of_mul_pos_left (h.win.shape.up.trans_le h.win.high) (pow_nonneg hs.le _)
  have hR := h.win.radius
  have he := ((sample h hy).motion h.win n).2
  rw [show Y+(n:ℝ) = X by unfold Y; ring,Nat.cast_zero,add_zero] at he
  have hg := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hn hs.le).trans hk)
    (show 0 ≤ (144*(radius+1)+2*C)*σ by positivity)
  linarith [initial_depth h hy hl]

theorem late (h : Data a G σ b C t) (hx : 0 ≤ X) (hl : L*σ ≤ 1/2)
    (hk : time b t L + 1 ≤ X*σ) : ray G X ∈ region a σ L := by
  let n := ⌊X⌋₊
  have hn : (n:ℝ) ≤ X := Nat.floor_le hx
  have he : X < n+1 := Nat.lt_floor_add_one X
  have hp := penetration h.win ((sample h (sub_nonneg.mpr hn)).prefix n) hl
    (by nlinarith [h.win.shape.pos,h.win.shape.small])
  simpa only [sub_add_cancel] using hp

theorem turn_chord (h : Data a G σ b C t) (hx : 0 ≤ X) :
    ∃ n : ℕ, let Z : ℕ → ℂ := fun i => ray G (X+i);
      phase a Z 0+2*Real.pi ≤ phase a Z (n+1) ∧ phase a Z n < phase a Z 0+2*Real.pi ∧
        phase a Z (n+1) ≤ phase a Z 0+2*Real.pi+17*σ ∧ (n+1:ℕ)*σ ≤ 16/t+1 ∧
        ‖disk a (Z (n+1))-disk a (Z 0)‖ ≤ fee radius C t*σ :=
  one_turn h.win (sample h hx) h.fine

end LeanLibrary.ZeroRayTurns
