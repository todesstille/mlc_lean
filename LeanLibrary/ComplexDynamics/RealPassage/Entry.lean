module

public import LeanLibrary.ComplexDynamics.RealPassage.Flight

/-! RealPassage — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

def entry (k : ℕ) := (advance 0)^[k] (-(1:ℝ)/2)

theorem entry_estimate (k : ℕ) : -(1:ℝ)/(k+2) ≤ entry k ∧ entry k < 0 := by
  induction k with
  | zero => norm_num [entry]
  | succ k ih =>
    have h : entry (k+1) = entry k + entry k ^ 2 := by
      simp only [entry,iterate_succ_apply',advance,zero_pow (by decide : 2 ≠ 0),add_zero]
    have hb : -(1:ℝ)/2 ≤ -(1:ℝ)/(k+2) := by
      rw [neg_div,neg_div,neg_le_neg_iff]
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [h,Nat.cast_succ]
    constructor
    · have hp := mul_nonneg (sub_nonneg.mpr ih.1)
        (show 0 ≤ 1 + entry k + -1/((k:ℝ)+2) by linarith [ih.1])
      have hu : -(1:ℝ)/(k+1+2) ≤ -1/(k+2)+(-1/(k+2))^2 := by
        field_simp
        linarith
      nlinarith
    nlinarith [mul_neg_of_neg_of_pos ih.2 (show 0 < 1+entry k by linarith [ih.1])]

theorem entry_zero : Tendsto entry atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => -(1:ℝ)/(n+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun n => (entry_estimate n).1) (fun n => (entry_estimate n).2.le)

theorem entry_limit (k : ℕ) :
    Tendsto (fun n => flight n k) atTop (𝓝 (entry k)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    simp only [flight,entry,iterate_succ_apply',advance]
    exact ih.add ((ih.pow _).add (speed_zero.pow _))

end LeanLibrary.RealPassage
