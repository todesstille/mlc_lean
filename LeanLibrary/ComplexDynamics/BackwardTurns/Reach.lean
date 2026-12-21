module

public import LeanLibrary.ComplexDynamics.BackwardTurns.Lift

/-! BackwardTurns — Reach. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardTurns

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

def fee (R C t : ℝ) := (144*(R+1)+2*C)*(2+16/t)+34

theorem reach (g : Window a σ R b C t) (p : Chain a R Z) (hs : 17*σ ≤ 1)
    (hu : v = ‖v‖*unitVec y) (hv : ‖disk a (Z 0)‖ ≤ ‖v‖)
    (hy : phase a Z 0 < y) (hk : y ≤ phase a Z 0+16) :
    ∃ n : ℕ, y ≤ phase a Z (n+1) ∧ phase a Z n < y ∧
      phase a Z (n+1) ≤ y+17*σ ∧ (n+1:ℕ)*σ ≤ 16/t+1 ∧
      ‖disk a (Z (n+1))-v‖ ≤ ‖v‖-‖disk a (Z 0)‖ + fee R C t*σ := by
  obtain ⟨n,h₀,h₁,h₂,h₃⟩ := hit g p hy hk
  refine ⟨n,h₀,h₁,h₂,h₃,?_⟩
  have hd := p.motion g (n+1)
  unfold depth at hd
  have hr : ‖disk a (Z (n+1))‖ ≤ ‖v‖ := by linarith [hd.1]
  have hc := chord (lift_phase g p (n+1)) hu
    (by rw [abs_of_nonneg (sub_nonneg.mpr h₀)]; linarith) hr (unit g.shape (p.mem _).im).le
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at hc
  have hC := pos_of_mul_pos_left (g.shape.up.trans_le g.high) (pow_nonneg g.shape.pos.le _)
  have hR := g.radius
  have hσ := g.shape.pos
  have hh := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (144*(R+1)+2*C)*σ by positivity)
  unfold fee
  linarith [hd.2]

theorem one_turn (g : Window a σ R b C t) (p : Chain a R Z) (hs : 17*σ ≤ 1) :
    ∃ n : ℕ, phase a Z 0+2*Real.pi ≤ phase a Z (n+1) ∧
      phase a Z n < phase a Z 0+2*Real.pi ∧
      phase a Z (n+1) ≤ phase a Z 0+2*Real.pi+17*σ ∧ (n+1:ℕ)*σ ≤ 16/t+1 ∧
      ‖disk a (Z (n+1))-disk a (Z 0)‖ ≤ fee R C t*σ := by
  have he : disk a (Z 0) = ‖disk a (Z 0)‖ * unitVec (phase a Z 0+2*Real.pi) := by
    rw [periodic]; exact lift_phase g p 0
  simpa only [sub_self,zero_add] using reach g p hs he le_rfl
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_lt_four])

end LeanLibrary.BackwardTurns
