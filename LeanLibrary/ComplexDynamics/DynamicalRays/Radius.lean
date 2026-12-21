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

theorem ray_arg {u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 < t) :
    radiusPoint u t ∈ puncturedBall ∧ depth (radiusPoint u t) = t := by
  -- BEGIN PROOF
  have hn : ‖radiusPoint u t‖ = Real.exp (-t) := by
    rw [radiusPoint, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  refine ⟨⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ?_⟩
  · rw [hn]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  · exact fun hz => (hn.trans_ne (Real.exp_pos _).ne') (by rw [mem_singleton_iff.mp hz, norm_zero])
  · rw [depth, hn, Real.log_exp, neg_neg]
  -- END PROOF

end LeanLibrary.DynamicalRays
