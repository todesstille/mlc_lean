module

public import LeanLibrary.ComplexDynamics.RayReturn.Defs

public section

namespace LeanLibrary.RayReturn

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

theorem endpoint_fixed {c x u : ℂ} {g : ℂ → ℂ} {p : ℕ} (h : ExternalSeries c g) (hu : ‖u‖ = 1)
    (he : squareIter p u = u) (hx : Lands g u x) :
    IsPeriodicPt (quadraticMap c) p x := by
  -- BEGIN PROOF
  have he' : squareIter p u = squareIter 0 u := by simpa [squareIter] using he
  change (quadraticMap c)^[p] x = x
  simpa only [Function.iterate_zero_apply] using endpoint_equation h hu he' (landing_endpoint hx)
  -- END PROOF

end LeanLibrary.RayReturn
