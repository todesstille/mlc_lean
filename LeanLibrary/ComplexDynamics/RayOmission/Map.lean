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

theorem window_regular {g : ℂ → ℂ} {c u : ℂ} {D t : ℝ} (h : ExteriorChart c g)
    (hm : MapsTo (probeArg u D t) unitBall puncturedBall)
    (ha : AnalyticOnNhd ℂ (probeArg u D t) unitBall)
    (hi : InjOn (probeArg u D t) unitBall) :
    AnalyticOnNhd ℂ (rayWindow g u D t) unitBall ∧ InjOn (rayWindow g u D t) unitBall := by
  -- BEGIN PROOF
  exact ⟨(analytic_external h.toExternalSeries).comp ha hm, h.bijective.injOn.comp hi hm⟩
  -- END PROOF

end LeanLibrary.RayOmission
