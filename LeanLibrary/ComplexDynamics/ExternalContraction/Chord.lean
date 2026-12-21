module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem approx_origin {c : ℂ} {F : ℂ → ℂ} (ha : Approx c F)
    (hd : ∀ z ∈ closedBall (0 : ℂ) (1/4), ‖deriv F z‖ ≤ 8)
    {z : ℂ} (hz : z ∈ seedDisk) : ‖F z - F 0‖ ≤ 1/4 := by
  -- BEGIN PROOF
  have hs : closedBall (0 : ℂ) (1 / 4) ⊆ unitBall :=
    closedBall_subset_ball (by norm_num)
  have hn : ‖z‖ < 1 / 32 := mem_ball_zero_iff.mp hz
  have hz' : z ∈ closedBall (0 : ℂ) (1 / 4) := mem_closedBall_zero_iff.mpr (by linarith)
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 4) := mem_closedBall_self (by norm_num)
  have hb := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (ha.analytic u (hs hu)).differentiableAt) hd hzero hz'
  rw [sub_zero] at hb
  linarith
  -- END PROOF

end LeanLibrary.ExternalContraction
