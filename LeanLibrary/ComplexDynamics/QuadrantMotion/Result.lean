module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Angle

/-! QuadrantMotion — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantMotion

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

variable {C : ℝ} {Z : ℕ → ℂ}

/-- Total loss of depth, second inequality of the motion lemma. -/
theorem sum_drift (h : Shape a σ) (g : Segment a R Z m)
    (hc : (param a).im ≤ C*σ^3) :
    0 ≤ depth a (Z 0) - depth a (Z m) ∧
    depth a (Z 0) - depth a (Z m) ≤ (144*(R+1)+2*C)*σ*(1+m*σ) := by
  let F (i : ℕ) := -depth a (Z i)
  have he : ∀ i ∈ Finset.range m,
      0 ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ 16*σ*(-(Z i).im)+2*C*σ^2 := by
    intro i hi
    have hl := Finset.mem_range.mp hi
    have hw := g.mem (i+1) hl
    rw [g.next i hl] at hw
    unfold F
    rw [g.next i hl,neg_sub_neg]
    exact drift h (g.mem i hl.le) hw hc
  have ha := Finset.sum_nonneg (fun i hi => (he i hi).1)
  have hb := Finset.sum_le_sum (fun i hi => (he i hi).2)
  rw [Finset.sum_range_sub] at ha hb
  simp only [F,neg_sub_neg] at ha hb
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hb
  have hw := mul_le_mul_of_nonneg_left (sum_depth h g) (show 0 ≤ 16*σ by linarith [h.pos])
  have hs := pos_of_mul_pos_left (h.up.trans_le hc) (pow_nonneg h.pos.le _)
  exact ⟨ha,by linarith [mul_pos hs h.pos]⟩

theorem turn (h : Shape a σ) (hz : Point R z) (hw : Point R (step a z))
    (hc : (param a).im ≤ C*σ^3) (hl : 32*C*σ*(R+1)^2 ≤ 1) :
    -17*σ ≤ arg (factor a z) ∧ arg (factor a z) ≤ -σ/(4*(R+1)^2) := by
  have hs := h.pos
  have hR : 0 ≤ R := (norm_nonneg _).trans hz.bound
  have ht := second_close h hw.im hc
  have hi : 8*C*σ^2 ≤ σ/(4*(R+1)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hl hs.le]
  have hu : σ/(4*(R+1)^2) ≤ σ := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact le_mul_of_one_le_right hs.le (by nlinarith)
  have hv := abs_le.mp (near_angle (ht.trans (by linarith [h.small])))
  have hf := first_angle h hz
  have hb : -17*σ ≤ arg (first a z)+arg (second a (step a z)) := by linarith [hv.1,hf.1]
  have hm : -σ/(2*(R+1)^2) = -(2*(σ/(4*(R+1)^2))) := by field_simp; norm_num
  have hk : arg (first a z)+arg (second a (step a z)) ≤ -σ/(4*(R+1)^2) := by
    rw [neg_div]; linarith [hv.2,hf.2]
  have hf₀ := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (first_bounds h hz).1)
  have hg₀ := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (second_lower h hw.im))
  rw [factor,arg_mul hf₀ hg₀]
  · exact ⟨hb,hk⟩
  exact ⟨by linarith [h.small,Real.pi_gt_three],
    hk.trans ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans Real.pi_pos.le)⟩

theorem change (h : Shape a σ) (hz : Point R z) (hw : Point R (step a z))
    (hc : (param a).im ≤ C*σ^3) (hl : 32*C*σ*(R+1)^2 ≤ 1) (hne : z ≠ a) :
    arg (disk a (step a z) / disk a z) ∈ Icc (-17*σ) (-σ/(4*(R+1)^2)) := by
  have hn := norm_pos_iff.mp (h.pos.trans_le (sep h hz.im))
  have hd : disk a z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hn
  rw [relation h hz hw,mul_div_cancel_left₀ _ hd]
  exact turn h hz hw hc hl

end LeanLibrary.QuadrantMotion
