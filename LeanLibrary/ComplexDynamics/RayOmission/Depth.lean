module

public import LeanLibrary.ComplexDynamics.RayOmission.Defs

public section

namespace LeanLibrary.RayOmission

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
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission
open LeanLibrary.RayTestDisk

theorem probe_depth {u w : ℂ} {D t : ℝ} (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t)
    (hw : w ∈ unitBall) :
    probeArg u D t w ∈ puncturedBall ∧ depth (probeArg u D t w) < t*(2*D) := by
  -- BEGIN PROOF
  obtain ⟨hp, hb⟩ := probe_range hd hw
  have hn : ‖probeArg u D t w‖ = Real.exp (-(t * (probeMap D w).re)) := by
    rw [probeArg, norm_mul, hu, one_mul, Complex.norm_exp, neg_mul, Complex.neg_re]
    simp [Complex.mul_re]
  refine ⟨⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ?_⟩
  · rw [hn, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos ht hp)
  · intro hz
    have hz' := mem_singleton_iff.mp hz
    rw [hz', norm_zero] at hn
    exact (Real.exp_pos _).ne' hn.symm
  · rw [depth, hn, Real.log_exp, neg_neg]
    exact mul_lt_mul_of_pos_left ((Complex.re_le_norm _).trans_lt hb) ht
  -- END PROOF

end LeanLibrary.RayOmission
