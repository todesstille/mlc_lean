module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Arguments

/-! QuadrantMotion — Depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

theorem angle_cost (h : Shape a σ) (hz : Point R z) :
    -z.im + (R+1)*arg (z+(1-a)) ≤ 9*(R+1)*σ := by
  let v := z+(1-a)
  have he : v.im = z.im+σ := by simp [v,h.im]
  have hr : 1/4 ≤ v.re := by
    simp only [v,add_re,sub_re,one_re]; linarith [hz.re,h.right]
  have hn := hr.trans (re_le_norm v)
  have hp : 0 < ‖v‖ := by linarith
  have hR : 0 ≤ R := (norm_nonneg _).trans hz.bound
  have hs := h.pos
  have hb : ‖v‖ ≤ R+1 := (norm_add_le ..).trans (add_le_add hz.bound h.norms.2)
  change -z.im+(R+1)*arg v ≤ _
  rcases lt_or_ge v.im 0 with hv|hv
  · have ha := neg_bound hv
    have hu : (R+1)*arg v ≤ v.im := by
      calc
        _ ≤ ‖v‖ * arg v := mul_le_mul_of_nonpos_right hb (arg_neg_iff.mpr hv).le
        _ ≤ v.im := by rw [mul_comm]; exact (le_div_iff₀ hp).mp ha
    nlinarith
  · have hu : |v.im|/‖v‖ ≤ 4*σ := by
      rw [abs_of_nonneg hv]
      exact (div_le_iff₀ hp).2 (by nlinarith [hz.im])
    have ha : arg v ≤ 8*σ := by
      linarith [le_abs_self (arg v),small_arg (z := v) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ R+1 by linarith)]

structure Segment (a : ℂ) (R : ℝ) (Z : ℕ → ℂ) (m : ℕ) : Prop where
  mem : ∀ i ≤ m, Point R (Z i)
  next : ∀ i < m, Z (i+1) = step a (Z i)

variable {Z : ℕ → ℂ}

/-- First inequality in the motion lemma, including an orbit through β. -/
theorem sum_depth (h : Shape a σ) (g : Segment a R Z m) :
    ∑ i ∈ Finset.range m, -(Z i).im ≤ 9*(R+1)*(1+m*σ) := by
  let F (i : ℕ) := arg (Z i-(1-a))
  have hi : ∀ i ∈ Finset.range m,
      -(Z i).im + (R+1)*(F (i+1)-F i) ≤ 9*(R+1)*σ := by
    intro i hi
    have he := Finset.mem_range.mp hi
    have hw := g.mem (i+1) he
    rw [g.next i he] at hw
    unfold F
    rw [g.next i he,identity h (g.mem i he.le) hw]
    exact angle_cost h (g.mem i he.le)
  have ht := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  have hf : -8 ≤ F m-F 0 := by
    unfold F
    linarith [neg_pi_lt_arg (Z m-(1-a)),arg_le_pi (Z 0-(1-a)),Real.pi_lt_four]
  have hR : 0 ≤ R := (norm_nonneg _).trans (g.mem 0 (Nat.zero_le _)).bound
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ R+1 by linarith)]

end LeanLibrary.QuadrantMotion
