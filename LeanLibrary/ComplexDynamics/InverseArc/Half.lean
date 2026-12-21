module

public import LeanLibrary.ComplexDynamics.InverseArc.Defs

public section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

theorem branch_half {H : ℂ → ℂ} {c x : ℂ} {n : ℕ} {R : ℝ}
    (h : DiskInverse c x n R H) (hr : 0 < R) {z : ℂ} (hz : z ∈ unitBall)
    (hd : dist ((quadraticMap c)^[n] (H z)) ((quadraticMap c)^[n] x) < R/2) :
    z ∈ closedBall (0 : ℂ) (1/2) := by
  -- BEGIN PROOF
  rw [h.identity z hz, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hd
  rw [mem_closedBall, dist_zero_right]
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ hr).mp
  simpa only [div_eq_mul_inv, one_mul] using hd
  -- END PROOF

end LeanLibrary.InverseArc
