module

public import LeanLibrary.ComplexDynamics.RealPassage.Residual

/-! RealPassage — Flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RealPassage

open Function Set Filter Metric Topology Real

variable {b x y : ℝ} {k n : ℕ}

def speed (n : ℕ) := π / n

def flight (n k : ℕ) := (advance (speed n))^[k] (-(1:ℝ)/2)

theorem speed_pos (hn : 0 < n) : 0 < speed n := by unfold speed;positivity

theorem speed_zero : Tendsto speed atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem flight_comparison {m : ℕ} (hn : 0 < n) (hk : k+m ≤ n+1)
    (hx : flight n k < 0) (hy : 0 < flight n (n+1-m)) :
    |residual (speed n) (flight n (n+1-m)) - residual (speed n) (flight n k) + k + m - 1| ≤
      8 * (flight n (n+1-m) - flight n k) := by
  have hb := speed_pos hn
  have hu : k ≤ n+1-m := by omega
  have hs := (passage hb (passage hb le_rfl k).1 (n+1-m-k)).2
  rw [← iterate_add_apply,Nat.sub_add_cancel hu] at hs
  change |time (speed n) (flight n (n+1-m)) - time (speed n) (flight n k) -
    ↑(n+1-m-k)| ≤ _ at hs
  have he : π / speed n = n := by unfold speed;field_simp
  rw [crossing hb hx hy,he,Nat.cast_sub hu,Nat.cast_sub (show m ≤ n+1 by omega),Nat.cast_add,Nat.cast_one] at hs
  convert hs using 2 <;> first | rfl | ring

theorem reciprocal_gap (hx : 0 < x) (hy : 0 < y) :
    |x⁻¹ - y⁻¹| ≤ |limitTime x - limitTime y| := by
  have hf (a d : ℝ) (ha : 0 < a) (hd : a ≤ d) :
      |a⁻¹ - d⁻¹| ≤ |limitTime a - limitTime d| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ ha hd))]
    refine le_trans ?_ (neg_le_abs _)
    have hh := log_le_log (by positivity : 0 < a^2) (show a^2 ≤ d^2 by gcongr)
    unfold limitTime
    linarith
  rcases le_total x y with h | h
  · exact hf x y hx h
  simpa only [abs_sub_comm y⁻¹,abs_sub_comm (limitTime y)] using hf y x hy h

end LeanLibrary.RealPassage
