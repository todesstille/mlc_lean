module

public import LeanLibrary.ComplexDynamics.BackwardProgress.Window

/-! BackwardProgress — Gain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BackwardProgress

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

theorem difference (h : Shape a σ) (hw : w.im < 0) :
    ‖1-disk a w‖*‖w-conj a‖ = 2*σ := by
  have hn := norm_pos_iff.mp (h.pos.trans_le (sep h hw))
  rw [← norm_mul,disk,sub_mul,one_mul,div_mul_cancel₀ _ hn,
    show w-conj a-(w-a) = a-conj a by ring,separation h]

theorem radial_gain (g : Window a σ R b C t) (hw : w.im < 0) :
    b*σ^2*‖1-disk a w‖^2 ≤ ‖second a w‖^2-1 := by
  have hs := g.shape.pos
  have hn := hs.trans_le (sep g.shape hw)
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  rw [mul_assoc,← mul_pow,difference g.shape hw,square_second g.shape hw]
  have hv := g.shape.up
  have he := mul_le_mul g.low (show σ ≤ σ-w.im+(param a).im by linarith) hs.le hv.le
  linarith

theorem gain (g : Window a σ R b C t) (hz : Point R z) (hw : Point R (step a z))
    (hu : 1/2 ≤ ‖disk a (step a z)‖) :
    b*σ^2*‖1-disk a (step a z)‖^2/16 ≤ ‖disk a (step a z)‖^2-‖disk a z‖^2 := by
  have hb := g.pos
  have hs := g.shape.pos
  have hf := (control g hz hw).two
  have he := congrArg (fun x : ℂ => ‖x‖) (relation g.shape hz hw)
  simp only [norm_mul] at he
  have hm : 1/4 ≤ ‖disk a z‖ := by
    linarith [mul_le_mul_of_nonneg_left hf (norm_nonneg (disk a z))]
  have ha := (first_bounds g.shape hz).1
  have hk : ‖second a (step a z)‖ ≤ ‖factor a z‖ := by
    rw [factor,norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  have hi := (radial_gain g hw.im).trans
    (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) hk 2) le_rfl)
  have hc : (1:ℝ)/16 ≤ ‖disk a z‖^2 := by nlinarith
  have hj := mul_le_mul hc hi (by positivity)
    (sq_nonneg _)
  rw [he,mul_pow]
  linarith

theorem rise (r : Ratio f σ t) (he : u = v*f) (hs : 0 < σ) :
    t*σ - 6*σ*‖1-u‖ ≤ v.im-u.im := by
  have hn : 0 < ‖f‖ := by linarith [r.one]
  have h₀ := norm_pos_iff.mp hn
  have hc : ‖f⁻¹-1‖ ≤ 6*σ := by
    rw [← one_div,div_sub_one h₀,norm_div,norm_sub_rev]
    exact (div_le_iff₀ hn).mpr (r.close.trans
      (le_mul_of_one_le_right (by positivity) r.one))
  have hi := im_le_norm ((f⁻¹-1)*(1-u))
  rw [norm_mul] at hi
  have hj := hi.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [show (f⁻¹-1)*(1-u) = f⁻¹ - 1 - v + u by rw [he]; field_simp; ring,
    add_im,sub_im,sub_im,one_im] at hj
  linarith [r.rise]

end LeanLibrary.BackwardProgress
