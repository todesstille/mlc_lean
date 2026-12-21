module

public import LeanLibrary.ComplexDynamics.RayPersistence.Defs

public section

namespace LeanLibrary.RayPersistence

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn

theorem arc_endpoint_control {c u x y : ℂ} {D r s ε : ℝ} {f : ℂ → ℂ}
    (hc : ContinuousOn (dynRay (seriesAt c) u) (Ioi 0))
    (hf : barrier f x r) (he : follows f (dynRay (seriesAt c) u) D)
    (hd : 1 < D) (hs : 0 < s) (hi : arcInside (dynRay (seriesAt c) u) x r s D)
    (hl : landsAt c u y) (hr : r < ε) : y ∈ ball x ε := by
  -- BEGIN PROOF
  exact closedBall_subset_ball hr (landing_inside hc hf he hd hs hi hl)
  -- END PROOF

end LeanLibrary.RayPersistence
