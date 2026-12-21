module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Defs

public section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

theorem inverse_inj {c x : ℂ} {n : ℕ} {R : ℝ} {H : ℂ → ℂ}
    (h : DiskInverse c x n R H) (hr : 0 < R) :
    InjOn H unitBall := by
  -- BEGIN PROOF
  intro z hz w hw he
  have himage := congrArg ((quadraticMap c)^[n]) he
  rw [h.identity z hz, h.identity w hw] at himage
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel himage)
  -- END PROOF

end LeanLibrary.PostcriticalDisk
