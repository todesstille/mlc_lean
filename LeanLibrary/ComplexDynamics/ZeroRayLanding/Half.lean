module

public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Defs

public section

namespace LeanLibrary.ZeroRayLanding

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
open LeanLibrary.RayQuadrant
open LeanLibrary.PeriodicLanding
open LeanLibrary.RayReturn

theorem half_step {g : ℂ → ℂ} {c : ℂ} (h : ExternalSeries c g) {t : ℝ} (ht : 0 < t) :
    quadraticMap c (dynRay g 1 (t/2)) = dynRay g 1 t := by
  -- BEGIN PROOF
  have he : (2 : ℝ) * (t / 2) = t := by ring
  simpa only [Function.iterate_one, pow_one, squareIter, one_pow, he] using
    ray_iterate h (norm_one : ‖(1 : ℂ)‖ = 1) (half_pos ht) 1
  -- END PROOF

end LeanLibrary.ZeroRayLanding
