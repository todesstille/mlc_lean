module

public import LeanLibrary.ComplexDynamics.DiskOmission.Defs

public section

namespace LeanLibrary.DiskOmission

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

theorem normalize_univalent {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f unitBall)
    (hi : InjOn f unitBall) (hd : deriv f 0 ≠ 0) :
    IsSchlicht (centerNorm f) := by
  -- BEGIN PROOF
  have hder (z : ℂ) (hz : z ∈ unitBall) :
      HasDerivAt (centerNorm f) (deriv f z / deriv f 0) z :=
    ((ha z hz).differentiableAt.hasDerivAt.sub_const (f 0)).div_const (deriv f 0)
  refine Complex.isSchlicht_iff.mpr ⟨fun z hz ↦ (hder z hz).differentiableAt.differentiableWithinAt,
    ?_, by simp [centerNorm], ?_⟩
  · intro x hx y hy he
    change (f x - f 0) / deriv f 0 = (f y - f 0) / deriv f 0 at he
    exact hi hx hy (sub_left_inj.mp ((div_left_inj₀ hd).mp he))
  · rw [(hder 0 (mem_ball_self zero_lt_one)).deriv, div_self hd]
  -- END PROOF

end LeanLibrary.DiskOmission
