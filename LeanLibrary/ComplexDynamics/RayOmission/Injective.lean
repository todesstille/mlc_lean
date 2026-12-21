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

theorem arg_inj {u : ℂ} {D t : ℝ} (hu : ‖u‖ = 1) (hd : 2 ≤ D) (ht : 0 < t)
    (hs : ∀ w ∈ unitBall, -Real.pi < (-(t : ℂ) * probeMap D w).im ∧
      (-(t : ℂ) * probeMap D w).im ≤ Real.pi) :
    InjOn (probeArg u D t) unitBall := by
  -- BEGIN PROOF
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  intro z hz w hw heq
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hs z hz).1 (hs z hz).2 (hs w hw).1 (hs w hw).2 (mul_left_cancel₀ hu' heq)
  exact (probe_regular hd).2 (mul_left_cancel₀ (neg_ne_zero.mpr ht') he)
  -- END PROOF

end LeanLibrary.RayOmission
