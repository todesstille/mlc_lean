module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Defs

public section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

theorem height_on_ray {u d : ℂ} (hd : d ∈ mandelbrotSet) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    potential d (dynRay (seriesAt d) u t) = t := by
  -- BEGIN PROOF
  obtain ⟨hz, ht'⟩ := ray_arg hu ht
  exact (ray_potential (chosen_chart hd).toExternalSeries hz ht').2
  -- END PROOF

end LeanLibrary.RayAvoidance
