module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem approx_derivative {c : ℂ} {F : ℂ → ℂ} (ha : Approx c F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv F z‖ ≤ 8 := by
  -- BEGIN PROOF
  have hin : closedBall z (1/2) ⊆ unitBall := by
    intro w hw
    have hz' := mem_closedBall.mp hz
    have hw' := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith [dist_triangle w z (0 : ℂ)] : dist w (0 : ℂ) < 1)
  have hc := ha.analytic.differentiableOn.diffContOnCl_ball hin
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (by norm_num : (0 : ℝ) < 1/2) hc (C := 4)
    (fun w hw => ha.bounded w (hin (sphere_subset_closedBall hw)))
  rw [iteratedDeriv_one] at hb
  exact hb.trans (by norm_num)
  -- END PROOF

end LeanLibrary.ExternalContraction
