module

public import LeanLibrary.ComplexDynamics.HighContraction.Defs

public section

namespace LeanLibrary.HighContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants

theorem high_close {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall)
    (hd : ∀ z ∈ closedBall (0 : ℂ) (1/4), ‖deriv g z‖ ≤ 8)
    {z : ℂ} (hz : z ∈ seedDisk) : ‖g z - g 0‖ ≤ 8 * ‖z‖ := by
  -- BEGIN PROOF
  have hs : closedBall (0 : ℂ) (1 / 4) ⊆ unitBall :=
    closedBall_subset_ball (by norm_num)
  have hn : ‖z‖ < 1 / 32 := mem_ball_zero_iff.mp hz
  have hz' : z ∈ closedBall (0 : ℂ) (1 / 4) := mem_closedBall_zero_iff.mpr (by linarith)
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 4) := mem_closedBall_self (by norm_num)
  have hg := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (ha u (hs hu)).differentiableAt) hd hzero hz'
  simpa only [sub_zero] using hg
  -- END PROOF

end LeanLibrary.HighContraction
