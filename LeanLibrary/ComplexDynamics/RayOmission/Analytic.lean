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

theorem arg_analytic (u : ℂ) {D : ℝ} (hd : 2 ≤ D) (t : ℝ) :
    AnalyticOnNhd ℂ (probeArg u D t) unitBall := by
  -- BEGIN PROOF
  intro w hw
  change AnalyticAt ℂ (fun v ↦ u * Complex.exp (-(t : ℂ) * probeMap D v)) w
  have ha := (probe_regular hd).1 w hw
  exact analyticAt_const.fun_mul ((analyticAt_const (v := -(t : ℂ))).fun_mul ha).cexp
  -- END PROOF

end LeanLibrary.RayOmission
