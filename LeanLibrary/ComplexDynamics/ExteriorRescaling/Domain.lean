module

public import LeanLibrary.ComplexDynamics.ExteriorRescaling.Defs

public section

namespace LeanLibrary.ExteriorRescaling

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

theorem arg_domain {z w : ℂ} (hz : z ∈ puncturedBall) (hw : w ∈ rightPlane)
    (he : ‖rescaledArg z w‖ = Real.exp (-(depth z * w.re))) :
    rescaledArg z w ∈ puncturedBall ∧ depth (rescaledArg z w) = depth z * w.re := by
  -- BEGIN PROOF
  have hp := mul_pos (depth_pos hz) (show 0 < w.re from hw)
  have hn : 0 < ‖rescaledArg z w‖ := he.symm ▸ Real.exp_pos _
  refine ⟨⟨mem_ball_zero_iff.mpr (he.symm ▸ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)),
    fun hzero ↦ (norm_pos_iff.mp hn) (mem_singleton_iff.mp hzero)⟩, ?_⟩
  rw [depth, he, Real.log_exp, neg_neg]
  -- END PROOF

end LeanLibrary.ExteriorRescaling
