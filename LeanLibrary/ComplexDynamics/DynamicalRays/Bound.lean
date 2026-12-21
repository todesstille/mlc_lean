module

public import LeanLibrary.ComplexDynamics.DynamicalRays.Defs

public section

namespace LeanLibrary.DynamicalRays

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit

theorem ray_bounded {g : ℂ → ℂ} {c u : ℂ} (h : ExternalSeries c g)
    (hd : ∀ t : ℝ, 0 < t → radiusPoint u t ∈ puncturedBall ∧ depth (radiusPoint u t) = t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dynRay g u t ∈ closedBall (0 : ℂ) (4 * Real.exp 1) := by
  -- BEGIN PROOF
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
    (nhdsGT_basis (0 : ℝ)).mem_of_mem zero_lt_one
  filter_upwards [hn] with t ht
  obtain ⟨hz, he⟩ := hd t ht.1
  have hb := collar_bound h hz (depth_radius hz)
  rw [he] at hb
  apply mem_closedBall_zero_iff.mpr
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) (by norm_num))
  -- END PROOF

end LeanLibrary.DynamicalRays
