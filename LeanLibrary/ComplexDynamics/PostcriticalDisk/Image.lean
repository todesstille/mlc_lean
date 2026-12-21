module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem inverse_range {c x : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ}
    (h : DiskInverse c x n R H) (hr : 0 < R) {z : ℂ} (hz : z ∈ unitBall) :
    (quadraticMap c)^[n] (H z) ∈ ball ((quadraticMap c)^[n] x) R := by
  -- BEGIN PROOF
  rw [h.identity z hz, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  -- END PROOF

end LeanLibrary.PostcriticalDisk
