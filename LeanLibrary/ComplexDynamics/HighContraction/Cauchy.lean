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

theorem high_cauchy {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g unitBall) (hb : ∀ z ∈ unitBall, ‖g z‖ ≤ 4)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv g z‖ ≤ 8 := by
  -- BEGIN PROOF
  have hin : closedBall z (1/2) ⊆ unitBall := by
    intro w hw
    have hz' := mem_closedBall.mp hz
    have hw' := mem_closedBall.mp hw
    exact mem_ball.mpr (by linarith [dist_triangle w z (0 : ℂ)] : dist w (0 : ℂ) < 1)
  have hc := ha.differentiableOn.diffContOnCl_ball hin
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (by norm_num : (0 : ℝ) < 1/2) hc (C := 4)
    (fun w hw => hb w (hin (sphere_subset_closedBall hw)))
  rw [iteratedDeriv_one] at hbound
  exact hbound.trans (by norm_num)
  -- END PROOF

end LeanLibrary.HighContraction
