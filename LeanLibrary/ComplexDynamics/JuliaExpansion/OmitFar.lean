module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Defs

public section

namespace LeanLibrary.JuliaExpansion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk

theorem omit_far {c x w : ℂ} {n : ℕ} {R K : ℝ} {H : ℂ → ℂ}
    (h : DiskInverse c x n R H) (hr : 0 < R)
    (hk : ‖(quadraticMap c)^[n] x‖ ≤ K) (hw : K + R < ‖(quadraticMap c)^[n] w‖) :
    w ∉ H '' unitBall := by
  -- BEGIN PROOF
  rintro ⟨z, hz, rfl⟩
  have hd := mem_ball.mp (inverse_range h hr hz)
  have he := dist_triangle ((quadraticMap c)^[n] (H z)) ((quadraticMap c)^[n] x) 0
  rw [dist_zero_right, dist_zero_right] at he
  linarith
  -- END PROOF

end LeanLibrary.JuliaExpansion
