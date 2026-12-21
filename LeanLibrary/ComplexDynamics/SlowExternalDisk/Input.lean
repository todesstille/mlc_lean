module

public import LeanLibrary.ComplexDynamics.CrossingIntervals.Result

/-! Part I §4. The derivative estimate on a disk in the exterior coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlowExternalDisk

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

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

theorem separation (hd : 1 < d) (hu : ‖u‖ = 1) (hn : u ≠ 1) (hp : u^d=u) :
    1 < d*‖u-1‖ := by
  by_contra! h
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hz : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : ‖u-1‖ ≤ 1/2 := by nlinarith [norm_nonneg (u-1)]
  have hi := abs_le.mp ((abs_re_le_norm _).trans he)
  rw [sub_re,one_re] at hi
  have hr : 0 ≤ u.re := by linarith [hi.1]
  have hs := small_arg hr
  rw [hu,div_one] at hs
  have hk := abs_im_le_norm (u-1)
  rw [sub_im,one_im,sub_zero] at hk
  have hl : |((d:ℂ)*log u).im| ≤ 2 := by
    rw [mul_im,natCast_re,natCast_im,log_im,zero_mul,add_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d:ℝ)),
      mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (d:ℝ))]
  have hf := log_exp (x := (d:ℂ)*log u)
    (by linarith [(abs_le.mp hl).1,Real.pi_gt_three])
    (by linarith [(abs_le.mp hl).2,Real.pi_gt_three])
  rw [exp_nat_mul,exp_log hz,hp] at hf
  have hm : log u ≠ 0 := fun h₀ => hn (by rw [← exp_log hz,h₀,exp_zero])
  have hg : (1:ℂ) = d := mul_right_cancel₀ hm (by rw [one_mul]; exact hf)
  exact (show (1:ℂ) ≠ d by exact_mod_cast hd.ne) hg

theorem norm_input (hu : ‖u‖ = 1) (s : ℝ) : ‖radiusPoint u s‖ = Real.exp (-s) := by
  rw [radiusPoint,norm_mul,hu,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem disk_inside (hu : ‖u‖ = 1) (hs : 0 < s) (h : s ≤ 1/4) :
    ball (radiusPoint u s) (s/4) ⊆ puncturedBall := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hr : Real.exp (-s) ≤ 1-s/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp s,mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp s) (show 0 ≤ 1-s/2 by linarith)]
  have hh := norm_sub_norm_le z (radiusPoint u s)
  rw [norm_input hu] at hh
  refine ⟨mem_ball_zero_iff.mpr (by linarith),?_⟩
  intro he
  rw [show z=0 from he,zero_sub,norm_neg,norm_input hu] at hz
  linarith [Real.add_one_le_exp (-s)]

theorem avoid_positive (hd : 1 < d) (hu : ‖u‖ = 1) (hn : u ≠ 1) (hp : u^d=u)
    (hs : 0 < s) (h : d*s ≤ 1/8) (hw : w ∈ ball (radiusPoint u s) (s/4))
    {l : ℝ} (hl : 0 < l) : w ≠ (l:ℂ) := by
  rintro rfl
  have hz : ‖radiusPoint u s-u‖ ≤ s := by
    rw [radiusPoint,← mul_sub_one,norm_mul,hu,one_mul,
      ← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)])]
    linarith [Real.add_one_le_exp (-s)]
  have hm := dist_triangle (l:ℂ) (radiusPoint u s) u
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hm
  rw [mem_ball,dist_eq_norm] at hw
  have hg : ‖(l:ℂ)-u‖ ≤ 2*s := by linarith
  have hh := abs_norm_sub_norm_le (l:ℂ) u
  rw [norm_real,Real.norm_eq_abs,abs_of_pos hl,hu] at hh
  have ha := dist_triangle u (l:ℂ) 1
  rw [dist_comm u (l:ℂ),dist_eq_norm,dist_eq_norm,dist_eq_norm,← ofReal_one,← ofReal_sub,
    norm_real,Real.norm_eq_abs,ofReal_one] at ha
  have hi : ‖u-1‖ ≤ 4*s := by linarith
  linarith [separation hd hu hn hp,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (d:ℝ))]

end LeanLibrary.SlowExternalDisk
