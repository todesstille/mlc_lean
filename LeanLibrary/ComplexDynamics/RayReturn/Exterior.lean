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

theorem landing_off_curve {c x u : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g)
    (hu : ‖u‖ = 1) (hx : Lands g u x) :
    ∀ t : ℝ, 0 < t → dynRay g u t ≠ x := by
  -- BEGIN PROOF
  have hb := endpoint_boundary h hu (landing_endpoint hx)
  have hc : x ∈ closure (filled c) := frontier_subset_closure hb
  rw [(filled_compact c).isClosed.closure_eq] at hc
  intro t ht he
  have hout : dynRay g u t ∈ outside c := external_maps h (ray_arg hu ht).1
  exact (outside_iff.mp (he ▸ hout)) hc
  -- END PROOF

end LeanLibrary.RayReturn
