module

public import LeanLibrary.ComplexDynamics.RayClock.Result

/-! Half-plane separation of continua at the quadratic cusp. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

theorem real_side (hz : ‖z‖ ≤ 1) : 1 ≤ (2-z).re := by
  simp only [sub_re,show (2:ℂ).re = 2 by norm_num]
  linarith [re_le_norm z]

theorem tangent (hz : ‖z‖ ≤ 1) (he : (2-z).re ≤ 1) : z = 1 := by
  have hh : z.re = 1 := by
    simp only [sub_re,show (2:ℂ).re = 2 by norm_num] at he
    linarith [re_le_norm z]
  have hi : z.im = 0 := by
    have hu := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [Complex.sq_norm,normSq_apply,hh] at hu
    nlinarith
  exact Complex.ext (by simpa using hh) (by simpa using hi)

theorem log_lip (hr : 0 < r) (hz : r ≤ z.re) (hw : r ≤ w.re) :
    ‖Complex.log z - Complex.log w‖ ≤ r⁻¹ * ‖z-w‖ := by
  refine (convex_halfSpace_re_ge r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (hr.trans_le ht)))).differentiableAt)
    ?_ hw hz
  intro t ht
  change r ≤ t.re at ht
  rw [Complex.deriv_log (mem_slitPlane_iff.mpr (Or.inl (hr.trans_le ht))),norm_inv]
  exact inv_anti₀ hr (ht.trans (re_le_norm _))

theorem log_strict_right (hz : 1 < z.re) (hw : 1 ≤ w.re) (hn : z ≠ w) :
    ‖Complex.log z - Complex.log w‖ < ‖z-w‖ := by
  let u := (z+w)/2
  have hm : u.re = (z.re+w.re)/2 := by simp [u]
  have hh : 1 < u.re := by linarith
  have hh' : 1 < min z.re u.re := lt_min hz hh
  have ha := log_lip (zero_lt_one.trans hh') (min_le_left z.re u.re) (min_le_right z.re u.re)
  have hb := log_lip one_pos hh.le hw
  rw [inv_one,one_mul] at hb
  have hx : ‖z-u‖ = ‖z-w‖/2 := by
    rw [show z-u = (z-w)/2 by unfold u;ring,norm_div];simp
  have hy : ‖u-w‖ = ‖z-w‖/2 := by
    rw [show u-w = (z-w)/2 by unfold u;ring,norm_div];simp
  have hi := inv_lt_one_of_one_lt₀ hh'
  have hj : 0 < ‖z-u‖ := hx.symm ▸ half_pos (norm_sub_pos_iff.mpr hn)
  linarith [norm_sub_le_norm_sub_add_norm_sub (Complex.log z) (Complex.log u) (Complex.log w),
    mul_lt_of_lt_one_left hj hi]

end LeanLibrary.CuspSeparation
