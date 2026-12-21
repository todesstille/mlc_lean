module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem initial_approx {c : ℂ} (hc : c ∈ mandelbrotSet) : Approx c (fun _ => 4) := by
  -- BEGIN PROOF
  refine ⟨fun _ _ => analyticAt_const, by norm_num [realStart], fun _ _ => by norm_num, ?_⟩
  intro z hz
  have hn : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
  have hp := norm_pos_iff.mpr hn
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  apply mem_escapingSet_quadraticPoly_of_max_lt
  rw [max_eq_right (norm_le_two_of_mem_mandelbrotSet hc), externalPoint, norm_div]
  norm_num
  apply (lt_div_iff₀ hp).mpr
  linarith
  -- END PROOF

end LeanLibrary.ExternalApproximants
