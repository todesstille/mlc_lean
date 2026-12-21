module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Defs

public section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

theorem chord_estimate {c z w : ℂ} {n : ℕ}
    (hi : (quadraticMap c)^[n] z - (quadraticMap c)^[n] w = chordFactor c n z w * (z-w))
    (hf : 2 < ‖chordFactor c n z w‖) :
    2 * dist z w ≤ dist ((quadraticMap c)^[n] z) ((quadraticMap c)^[n] w) := by
  -- BEGIN PROOF
  rw [dist_eq_norm, dist_eq_norm, hi, norm_mul]
  exact mul_le_mul_of_nonneg_right hf.le (norm_nonneg _)
  -- END PROOF

end LeanLibrary.QuadraticSecants
