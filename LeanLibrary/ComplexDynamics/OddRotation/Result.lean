module

public import LeanLibrary.ComplexDynamics.OddRotation.Kernel

/-! Rotation control through the odd square root on the disk of radius 4/5. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OddRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.Golusin
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b R : ℝ}

theorem exp_lower : 10 < Real.exp 2.4 := by
  rw [show (2.4:ℝ) = (48:ℕ) * 0.05 by norm_num,Real.exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num : (10:ℝ) < (0.05+1)^48)
    (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _)

theorem energy_bound (hw : ‖w‖^2 ≤ 4/5) : energy w 0.995 < 1.2 := by
  have ha : 0 < 1-‖w‖^2/0.995^2 := by ring_nf;linarith
  have hb : 0 < 1+‖w‖^2/0.995^2 := by positivity
  have ht := (Real.log_lt_iff_lt_exp (div_pos hb ha)).mpr
    (lt_trans ((div_lt_iff₀ ha).mpr (by ring_nf;linarith : 1+‖w‖^2/0.995^2 < 10*(1-‖w‖^2/0.995^2)))
      exp_lower)
  rw [Real.log_div hb.ne' ha.ne'] at ht
  unfold energy;linarith

theorem disk_clear (hf : IsSchlicht f) (hn : w ≠ 0) (ho : f (-w) = -f w)
    (hw : ‖w‖^2 ≤ 4/5) : ‖w/f w-1‖ < 1 := by
  have ht : ‖w‖ < 0.9 := by nlinarith
  have hh := odd_tail hf (ht.trans (by norm_num : (0.9:ℝ)<0.995)) (by norm_num) hn ho
  have he : ‖tail f w‖ ≤ 1.11 := by linarith [energy_bound hw]
  rw [show w/f w-1 = w*tail f w by rw [tail_eq hf hn,mul_sub,mul_inv_cancel₀ hn,div_eq_mul_inv],
    norm_mul]
  exact (mul_le_mul ht.le he (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)

theorem square_slit (hz : ‖z-1‖ < 1) : z^2 ∈ slitPlane := by
  have hr := neg_le_abs (z-1).re
  have ht := abs_re_le_norm (z-1)
  rw [sub_re,one_re] at hr ht
  have hx : 0 < z.re := by linarith
  rw [mem_slitPlane_iff,pow_two,mul_im,mul_re,mul_comm z.im z.re,← two_mul]
  by_cases hn : z.im = 0
  · left;rw [hn];nlinarith
  · right;exact mul_ne_zero (by norm_num) (mul_ne_zero hx.ne' hn)

/-- For every normalized injection on the unit disk, the reciprocal
quotient avoids the negative real ray up to and including radius 4/5. -/
theorem rotation (hf : IsSchlicht f) (hn : z ≠ 0) (hz : ‖z‖ ≤ 4/5) :
    z/f z ∈ slitPlane := by
  let w := Complex.sqrt z
  have he : w^2 = z := Complex.sq_sqrt _
  have hw : ‖w‖^2 ≤ 4/5 := by rw [← norm_pow,he];exact hz
  have hw' : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by nlinarith)
  obtain ⟨g,hg,ho,hq,_⟩ := Complex.exists_odd_isSchlicht_sq_eq hf
  have h0 : w ≠ 0 := by intro h;rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at he;exact hn he.symm
  have hs := square_slit (disk_clear hg h0 (ho _ hw') hw)
  rw [div_pow,hq _ hw',he] at hs
  exact hs

theorem rotation_inv (hf : IsSchlicht f) (hn : z ≠ 0) (hz : ‖z‖ ≤ 4/5) :
    f z/z ∈ slitPlane := by
  rw [← inv_div]
  have hs := rotation hf hn hz
  generalize z/f z = q at hs ⊢
  have hh : q ≠ 0 := by intro he;simp [he,mem_slitPlane_iff] at hs
  rw [mem_slitPlane_iff,inv_re,inv_im]
  have hp := Complex.normSq_pos.mpr hh
  exact (mem_slitPlane_iff.mp hs).imp (fun h => div_pos h hp)
    (fun h => div_ne_zero (neg_ne_zero.mpr h) hp.ne')

end LeanLibrary.OddRotation
