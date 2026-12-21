module

public import LeanLibrary.ComplexDynamics.ParabolicIsolation.Defs

public section

namespace LeanLibrary.ParabolicIsolation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift

theorem scale_outside {A z a : ℂ} {ν : ℕ} (hn : 0 < ν) (ha : A ≠ 0)
    {r : ℝ} (hr : 0 < r) (hz : z ∉ ball a r) :
    (petalScale a A ν z).re ≤ ((ν:ℝ) * ‖A‖ * r^ν)⁻¹ := by
  -- BEGIN PROOF
  have hd : r ≤ ‖z - a‖ := by
    rwa [mem_ball, dist_eq_norm, not_lt] at hz
  refine (Complex.re_le_norm _).trans ?_
  rw [petalScale, norm_inv, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow]
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hn
  apply inv_anti₀ (mul_pos (mul_pos hν (norm_pos_iff.mpr ha)) (pow_pos hr ν))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd _) (by positivity)
  -- END PROOF

end LeanLibrary.ParabolicIsolation
