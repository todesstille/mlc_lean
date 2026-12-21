module

public import LeanLibrary.ComplexDynamics.PeriodicLanding.Defs

public section

namespace LeanLibrary.PeriodicLanding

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
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn
open LeanLibrary.MultiplierComparison

theorem landing_julia {g : ℂ → ℂ} {c x u : ℂ} (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (hx : Lands g u x) : x ∈ Dynamics.juliaSet (quadraticMap c) := by
  -- BEGIN PROOF
  have hb : x ∈ juliaBoundary c := endpoint_boundary h hu (landing_endpoint hx)
  rw [← eval_quadraticPoly_eq_quadraticMap c,
    Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet (P := quadraticPoly c) (by simp)]
  exact hb
  -- END PROOF

end LeanLibrary.PeriodicLanding
