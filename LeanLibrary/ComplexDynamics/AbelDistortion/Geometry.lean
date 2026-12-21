module

public import LeanLibrary.ComplexDynamics.AbelDistortion.Defs

public section

namespace LeanLibrary.AbelDistortion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem rescale_maps {w : ℂ} {R : ℝ} (hr : 0 < R) :
    MapsTo (fun z : ℂ => w + R*z) (ball 0 1) (ball w R) ∧
    Injective (fun z : ℂ => w + R*z) := by
  -- BEGIN PROOF
  have hn : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  · intro x y he
    exact mul_left_cancel₀ hn (add_left_cancel he)
  -- END PROOF

end LeanLibrary.AbelDistortion
