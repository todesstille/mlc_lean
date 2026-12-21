module

public import LeanLibrary.ComplexDynamics.RegularRayLift.Defs

public section

namespace LeanLibrary.RegularRayLift

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalEscape

theorem lift_continuous {u d : ℂ} (hd : d ∈ mandelbrotSet) (hu : ‖u‖ = 1) :
    ContinuousOn (dynRay (seriesAt d) u) (Ioi 0) := by
  -- BEGIN PROOF
  exact (ray_data (chosen_chart hd).toExternalSeries hu).1
  -- END PROOF

end LeanLibrary.RegularRayLift
