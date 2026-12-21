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

theorem stable_arc {c u x : ℂ} {D r s : ℝ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hs : 0 < s)
    (hi : arcInside (dynRay (seriesAt c) u) x r s D) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, arcInside (dynRay (seriesAt d) u) x r s D := by
  -- BEGIN PROOF
  exact arc_stability hu hc isCompact_Icc (fun _ ht ↦ hs.trans_le ht.1) isOpen_ball hi
  -- END PROOF

end LeanLibrary.RayPersistence
