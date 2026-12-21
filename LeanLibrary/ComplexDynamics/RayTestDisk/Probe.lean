module

public import LeanLibrary.ComplexDynamics.RayTestDisk.Defs

public section

namespace LeanLibrary.RayTestDisk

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

theorem probe_mem {D : ℝ} (hp : 0 < 1-1/D) (hl : 1-1/D < radiusRatio D) :
    probePoint D ∈ unitBall := by
  -- BEGIN PROOF
  have hr := hp.trans hl
  apply mem_ball_zero_iff.mpr
  rw [probePoint, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hp hr)]
  exact (div_lt_one hr).mpr hl
  -- END PROOF

end LeanLibrary.RayTestDisk
