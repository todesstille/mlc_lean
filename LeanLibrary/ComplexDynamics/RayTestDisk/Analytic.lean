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

theorem probe_analytic {D : ℝ} (hn : ∀ w ∈ unitBall, 1 - (radiusRatio D : ℂ)*w ≠ 0) :
    AnalyticOnNhd ℂ (probeMap D) unitBall := by
  -- BEGIN PROOF
  intro w hw
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 - (radiusRatio D : ℂ) * z) w :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact ha.inv (hn w hw)
  -- END PROOF

end LeanLibrary.RayTestDisk
